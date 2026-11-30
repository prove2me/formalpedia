-- Prove2me | Definitions.hex_e4.hex_1d.Def_CS494_T11U6
-- name    : CS494_T11U6
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:19:19.979044+00:00
-- url     : https://prove2.me/theorems/e41d33fc-289f-5fb0-9075-90ed53cf8eda
-- title:
--   Catalytic circuit evaluation library, unit 6 (word machine compiler, part 2)
-- statement:
--   Library unit for the machine-level formalization of Theorem 1.1 (catalytic evaluation of symmetric circuits): structured machine code and its compiler to the catalytic machine model, a word machine (L1) with Hoare-style specifications and macros, the abstract Cook-trick recursion over registers, and the register/encoding layouts used by the evaluator. It contains definitions together with the lemmas about them that later units use.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.1, proof of Theorem 1.1

import Definitions.hex_0f.hex_15.Def_CS494_T11U5

section
set_option autoImplicit false
namespace CS494.L1C
open CatalyticSorting494.Sorting
theorem colIn0 (W : ℕ) (st : St) (i : ℕ) : colIn W st [] i = [] := rfl
theorem colIn1 (W : ℕ) (st : St) (a : Wd) (i : ℕ) (hi : i < W) :
    colIn W st [16 + a.val] i = [(st.w a).testBit i] := by
  simp [colIn, trackBit_word, hi]
theorem colIn2 (W : ℕ) (st : St) (a b : Wd) (i : ℕ) (hi : i < W) :
    colIn W st [16 + a.val, 16 + b.val] i = [(st.w a).testBit i, (st.w b).testBit i] := by
  simp [colIn, trackBit_word, hi]
def φcol (o c' : List Bool → Bool → Bool → Bool → Bool) : ColFn :=
  fun bs ib db c => (o bs ib db c, ib, db, c' bs ib db c)
def wOp (t : View → Bool) (rs : List ℕ) (d : Wd) (φ : ColFn) (fz : Bool) (g : Bool → Bool) : Code :=
  sweepOp t rs (some (16 + d.val)) φ [] none trB (if fz then some (16 + d.val) else none) g
def kT : View → Bool := fun _ => true
def kF : View → Bool := fun _ => false
def φar (fx fy : List Bool → Bool) (wout : Bool) : ColFn :=
  φcol (fun bs _ _ c => wout && xor (fx bs) (xor (fy bs) c)) (fun bs _ _ c => maj (fx bs) (fy bs) c)
abbrev OpOK (x : List Bool) (W S : ℕ) (st st' : St) (c : Code) : Prop :=
  ∀ d, Rel W S st d → ∃ d' n, Exec x c d d' n ∧ Rel W S st' d' ∧ n ≤ opCost W S
theorem two_mul_testBit (x i : ℕ) : (2 * x).testBit (i + 1) = x.testBit i := by
  rw [Nat.testBit_add_one]; congr 1; omega
theorem two_mul_testBit0 (x : ℕ) : (2 * x).testBit 0 = false := by
  simp [Nat.testBit_zero]
theorem bit01_testBit (p : Prop) [Decidable p] (i : ℕ) :
    (if p then 1 else 0 : ℕ).testBit i = (decide (i = 0) && decide p) := by
  split_ifs with h <;> cases i <;> simp [h, Nat.testBit_zero, Nat.testBit_add_one]
theorem bit01_lt (p : Prop) [Decidable p] (W : ℕ) (hW : 1 ≤ W) : (if p then 1 else 0 : ℕ) < 2 ^ W := by
  have : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  split_ifs <;> omega
theorem adder_ok (x : List Bool) (W S : ℕ) (st : St) (rs : List ℕ) (dd : Wd) (fx fy : List Bool → Bool)
    (X Y : ℕ) (b : Bool) (hrs : ∀ k ∈ rs, 16 ≤ k ∧ k < 64) (hrsl : rs.length ≤ 3)
    (hx : ∀ i, i < W → fx (colIn W st rs i) = X.testBit i)
    (hy : ∀ i, i < W → fy (colIn W st rs i) = Y.testBit i) :
    OpOK x W S st (st.set dd ((X + Y + b.toNat) % 2 ^ W))
      (wOp (fun _ => b) rs dd (φar fx fy true) false id) := by
  intro d hr
  refine wordop_rel x W S st (fun _ => b) rs (φar fx fy true) dd false id _ (Nat.mod_lt _ (by positivity))
    hrs hrsl b (fun _ _ _ => rfl) (cc X Y b) rfl (fun i hi => ?_) (fun i hi _ => ?_) (fun h => by cases h)
    (fun _ _ => rfl) (fun _ _ => rfl) d hr
  · simp only [φar, φcol, hx i hi, hy i hi]; rfl
  · simp only [φar, φcol, hx i hi, hy i hi, Bool.true_and]
    rw [Nat.testBit_mod_two_pow, add_testBit]; simp [hi]
theorem op_zero_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) :
    OpOK x W S st ((Op.zero dd).apply x W st)
      (wOp kF [] dd (φcol (fun _ _ _ _ => false) (fun _ _ _ c => c)) false id) := by
  intro d hr
  refine wordop_rel x W S st kF [] _ dd false id 0 (by positivity) (by simp) (by simp) false
    (fun _ _ _ => rfl) (fun _ => false) rfl (fun i hi => rfl) (fun i hi _ => ?_) (fun h => by cases h)
    (fun _ _ => rfl) (fun _ _ => rfl) d hr
  simp [φcol]
theorem op_inc_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) :
    OpOK x W S st ((Op.inc dd).apply x W st)
      (wOp (fun _ => true) [16 + dd.val] dd (φar (fun bs => bs.headD false) (fun _ => false) true) false id) := by
  have := adder_ok x W S st [16 + dd.val] dd (fun bs => bs.headD false) (fun _ => false) (st.w dd) 0 true
    (by simp; omega) (by simp) (fun i hi => by rw [colIn1 _ _ _ _ hi]; rfl) (fun i hi => by simp)
  simpa [Op.apply] using this
theorem op_dec_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) :
    OpOK x W S st ((Op.dec dd).apply x W st)
      (wOp (fun _ => false) [16 + dd.val] dd (φar (fun bs => bs.headD false) (fun _ => true) true) false id) := by
  have := adder_ok x W S st [16 + dd.val] dd (fun bs => bs.headD false) (fun _ => true) (st.w dd) (2 ^ W - 1)
    false (by simp; omega) (by simp) (fun i hi => by rw [colIn1 _ _ _ _ hi]; rfl)
    (fun i hi => by rw [Nat.testBit_two_pow_sub_one]; simp [hi])
  simpa [Op.apply] using this
theorem op_add_ok (x : List Bool) (W S : ℕ) (st : St) (dd a b : Wd) :
    OpOK x W S st ((Op.add dd a b).apply x W st)
      (wOp (fun _ => false) [16 + a.val, 16 + b.val] dd
        (φar (fun bs => bs.headD false) (fun bs => bs.tail.headD false) true) false id) := by
  have := adder_ok x W S st [16 + a.val, 16 + b.val] dd (fun bs => bs.headD false)
    (fun bs => bs.tail.headD false) (st.w a) (st.w b) false (by simp; omega) (by simp)
    (fun i hi => by rw [colIn2 _ _ _ _ _ hi]; rfl) (fun i hi => by rw [colIn2 _ _ _ _ _ hi]; rfl)
  simpa [Op.apply] using this
theorem op_sub_ok (x : List Bool) (W S : ℕ) (st : St) (dd a b : Wd) (hb : st.w b < 2 ^ W) :
    OpOK x W S st ((Op.sub dd a b).apply x W st)
      (wOp (fun _ => true) [16 + a.val, 16 + b.val] dd
        (φar (fun bs => bs.headD false) (fun bs => !bs.tail.headD false) true) false id) := by
  have := adder_ok x W S st [16 + a.val, 16 + b.val] dd (fun bs => bs.headD false)
    (fun bs => !bs.tail.headD false) (st.w a) (2 ^ W - 1 - st.w b) true (by simp; omega) (by simp)
    (fun i hi => by rw [colIn2 _ _ _ _ _ hi]; rfl)
    (fun i hi => by rw [colIn2 _ _ _ _ _ hi, comp_testBit _ _ _ hb]; simp [hi])
  have e : st.w a + (2 ^ W - 1 - st.w b) + (true).toNat = st.w a + (2 ^ W - st.w b) := by
    simp; omega
  rw [e] at this
  simpa [Op.apply] using this
theorem op_copy_ok (x : List Bool) (W S : ℕ) (st : St) (dd a : Wd) :
    OpOK x W S st ((Op.copy dd a).apply x W st)
      (wOp kF [16 + a.val] dd (φcol (fun bs _ _ _ => bs.headD false) (fun _ _ _ c => c)) false id) := by
  intro d hr
  refine wordop_rel x W S st kF _ _ dd false id (st.w a) (hr.ok_w a) (by simp; omega) (by simp) false
    (fun _ _ _ => rfl) (fun _ => false) rfl (fun i hi => rfl) (fun i hi _ => ?_) (fun h => by cases h)
    (fun _ _ => rfl) (fun _ _ => rfl) d hr
  simp [φcol, colIn1 _ _ _ _ hi]
theorem op_shl_ok (x : List Bool) (W S : ℕ) (st : St) (dd a : Wd) :
    OpOK x W S st ((Op.shl dd a).apply x W st)
      (wOp kF [16 + a.val] dd (φcol (fun _ _ _ c => c) (fun bs _ _ _ => bs.headD false)) false id) := by
  intro d hr
  refine wordop_rel x W S st kF _ _ dd false id _ (Nat.mod_lt _ (by positivity)) (by simp; omega) (by simp)
    false (fun _ _ _ => rfl) (fun i => (2 * st.w a).testBit i) (two_mul_testBit0 _) (fun i hi => ?_)
    (fun i hi _ => ?_) (fun h => by cases h) (fun _ _ => rfl) (fun _ _ => rfl) d hr
  · simp [φcol, colIn1 _ _ _ _ hi, two_mul_testBit]
  · simp [φcol, Nat.testBit_mod_two_pow, hi]
theorem op_bit_ok (x : List Bool) (W S : ℕ) (st : St) (dd a b : Wd) (f : Bool → Bool → Bool) (v : ℕ)
    (hv : v < 2 ^ W) (hf : ∀ i, i < W → v.testBit i = f ((st.w a).testBit i) ((st.w b).testBit i)) :
    OpOK x W S st (st.set dd v)
      (wOp kF [16 + a.val, 16 + b.val] dd
        (φcol (fun bs _ _ _ => f (bs.headD false) (bs.tail.headD false)) (fun _ _ _ c => c)) false id) := by
  intro d hr
  refine wordop_rel x W S st kF _ _ dd false id v hv (by simp; omega) (by simp) false
    (fun _ _ _ => rfl) (fun _ => false) rfl (fun i hi => rfl) (fun i hi _ => ?_) (fun h => by cases h)
    (fun _ _ => rfl) (fun _ _ => rfl) d hr
  simp [φcol, colIn2 _ _ _ _ _ hi, hf i hi]
theorem op_band_ok (x : List Bool) (W S : ℕ) (st : St) (dd a b : Wd) (hr0 : ∀ i, st.w i < 2 ^ W) :
    OpOK x W S st ((Op.band dd a b).apply x W st)
      (wOp kF [16 + a.val, 16 + b.val] dd
        (φcol (fun bs _ _ _ => (bs.headD false) && (bs.tail.headD false)) (fun _ _ _ c => c)) false id) :=
  op_bit_ok x W S st dd a b (fun p q => p && q) _ (Nat.and_lt_two_pow _ (hr0 b))
    (fun i _ => Nat.testBit_and _ _ _)
theorem op_bor_ok (x : List Bool) (W S : ℕ) (st : St) (dd a b : Wd) (hr0 : ∀ i, st.w i < 2 ^ W) :
    OpOK x W S st ((Op.bor dd a b).apply x W st)
      (wOp kF [16 + a.val, 16 + b.val] dd
        (φcol (fun bs _ _ _ => (bs.headD false) || (bs.tail.headD false)) (fun _ _ _ c => c)) false id) :=
  op_bit_ok x W S st dd a b (fun p q => p || q) _ (Nat.or_lt_two_pow (hr0 a) (hr0 b))
    (fun i _ => Nat.testBit_or _ _ _)
theorem op_bxor_ok (x : List Bool) (W S : ℕ) (st : St) (dd a b : Wd) (hr0 : ∀ i, st.w i < 2 ^ W) :
    OpOK x W S st ((Op.bxor dd a b).apply x W st)
      (wOp kF [16 + a.val, 16 + b.val] dd
        (φcol (fun bs _ _ _ => xor (bs.headD false) (bs.tail.headD false)) (fun _ _ _ c => c)) false id) :=
  op_bit_ok x W S st dd a b (fun p q => xor p q) _ (Nat.xor_lt_two_pow (hr0 a) (hr0 b))
    (fun i _ => Nat.testBit_xor _ _ _)
theorem op_lt_ok (x : List Bool) (W S : ℕ) (st : St) (dd a b : Wd) (hW : 1 ≤ W)
    (hr0 : ∀ i, st.w i < 2 ^ W) :
    OpOK x W S st ((Op.lt dd a b).apply x W st)
      (wOp kT [16 + a.val, 16 + b.val] dd
        (φar (fun bs => bs.headD false) (fun bs => !bs.tail.headD false) false) true (fun c => !c)) := by
  intro d hr
  have hy : ∀ i, i < W → (!(colIn W st [16 + a.val, 16 + b.val] i).tail.headD false) =
      (2 ^ W - 1 - st.w b).testBit i := fun i hi => by
    rw [colIn2 _ _ _ _ _ hi, comp_testBit _ _ _ (hr0 b)]; simp [hi]
  have hx : ∀ i, i < W → (colIn W st [16 + a.val, 16 + b.val] i).headD false = (st.w a).testBit i :=
    fun i hi => by rw [colIn2 _ _ _ _ _ hi]; rfl
  refine wordop_rel x W S st kT _ _ dd true (fun c => !c) _ (bit01_lt _ W hW) (by simp; omega) (by simp)
    true (fun _ _ _ => rfl) (cc (st.w a) (2 ^ W - 1 - st.w b) true) rfl (fun i hi => ?_)
    (fun i hi h0 => ?_) (fun _ => ?_) (fun _ _ => rfl) (fun _ _ => rfl) d hr
  · simp only [φar, φcol, hx i hi, hy i hi]; rfl
  · simp only [φar, φcol, Bool.false_and]; rw [bit01_testBit]; simp [h0 rfl]
  · rw [cc_out, bit01_testBit, Nat.mod_eq_of_lt (hr0 a), Nat.mod_eq_of_lt (by have := hr0 b; omega)]
    have := hr0 b
    simp only [Bool.toNat_true, decide_true, Bool.true_and]
    by_cases h : st.w a < st.w b
    · simp [h]; omega
    · simp [h]; omega
theorem op_eqz_ok (x : List Bool) (W S : ℕ) (st : St) (dd a : Wd) (hW : 1 ≤ W)
    (hr0 : ∀ i, st.w i < 2 ^ W) (pos : Bool) :
    OpOK x W S st (st.set dd (if (st.w a = 0) = pos then 1 else 0))
      (wOp kF [16 + a.val] dd (φcol (fun _ _ _ _ => false) (fun bs _ _ c => c || bs.headD false)) true
        (fun c => if pos then !c else c)) := by
  intro d hr
  refine wordop_rel x W S st kF _ _ dd true _ _ (bit01_lt _ W hW) (by simp; omega) (by simp)
    false (fun _ _ _ => rfl) (oc (st.w a)) rfl (fun i hi => ?_)
    (fun i hi h0 => ?_) (fun _ => ?_) (fun _ _ => rfl) (fun _ _ => rfl) d hr
  · simp only [φcol, colIn1 _ _ _ _ hi]; rfl
  · simp only [φcol]; rw [bit01_testBit]; simp [h0 rfl]
  · rw [oc_eq, bit01_testBit, Nat.mod_eq_of_lt (hr0 a)]
    cases pos <;> by_cases h : st.w a = 0 <;> simp [h]
theorem op_getIA_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) :
    OpOK x W S st ((Op.getIA dd).apply x W st)
      (wOp kF [] dd (φcol (fun _ ib _ _ => ib) (fun _ _ _ c => c)) false id) := by
  intro d hr
  exact wordop_rel x W S st kF [] _ dd false id st.ia hr.ok_ia (by simp) (by simp) false
    (fun _ _ _ => rfl) (fun _ => false) rfl (fun i hi => rfl) (fun i hi _ => rfl) (fun h => by cases h)
    (fun _ _ => rfl) (fun _ _ => rfl) d hr
theorem op_getDA_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) :
    OpOK x W S st ((Op.getDA dd).apply x W st)
      (wOp kF [] dd (φcol (fun _ _ db _ => db) (fun _ _ _ c => c)) false id) := by
  intro d hr
  exact wordop_rel x W S st kF [] _ dd false id st.da hr.ok_da (by simp) (by simp) false
    (fun _ _ _ => rfl) (fun _ => false) rfl (fun i hi => rfl) (fun i hi _ => rfl) (fun h => by cases h)
    (fun _ _ => rfl) (fun _ _ => rfl) d hr
theorem absOf_it_address (W : ℕ) (st : St) (m : ℕ) (hia : st.ia < 2 ^ W) :
    (absOf W st m).it.address = st.ia := by
  rw [address_eq]; simp only [absOf]; rw [addrL_natBits, Nat.mod_eq_of_lt]
  calc st.ia < 2 ^ W := hia
    _ ≤ 2 ^ (W + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
theorem absOf_dt_address (W : ℕ) (st : St) (m : ℕ) (hda : st.da < 2 ^ W) :
    (absOf W st m).dt.address = st.da := by
  rw [address_eq]; simp only [absOf]; rw [addrL_natBits, Nat.mod_eq_of_lt]
  calc st.da < 2 ^ W := hda
    _ ≤ 2 ^ (W + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
theorem op_load_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) (hW : 1 ≤ W) (t : View → Bool) (b : Bool)
    (ht : ∀ m d, Repr (peakBound W S) { absOf W st m with k := 2 } d → t (d.view x) = b) :
    OpOK x W S st (st.set dd (if b then 1 else 0))
      (wOp t [] dd (φcol (fun _ _ _ c => c) (fun _ _ _ _ => false)) false id) := by
  intro d hr
  refine wordop_rel x W S st t [] _ dd false id _ (bit01_lt _ W hW) (by simp) (by simp)
    b ht (fun i => decide (i = 0) && b) (by simp) (fun i hi => ?_)
    (fun i hi _ => ?_) (fun h => by cases h) (fun _ _ => rfl) (fun _ _ => rfl) d hr
  · simp [φcol]
  · simp only [φcol]; rw [bit01_testBit]; simp
theorem op_readIn_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) (hW : 1 ≤ W) (hia : st.ia < 2 ^ W) :
    OpOK x W S st ((Op.readIn dd).apply x W st)
      (wOp (fun v => v.inputBit) [] dd (φcol (fun _ _ _ c => c) (fun _ _ _ _ => false)) false id) :=
  op_load_ok x W S st dd hW _ (x.getD st.ia false) (fun m d hd => by
    rw [view_inputBit x hd]; simp only []; rw [show ({ absOf W st m with k := 2 } : Abs).it = (absOf W st m).it from rfl,
      absOf_it_address W st m hia])
theorem op_readD_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) (hW : 1 ≤ W) (hda : st.da < 2 ^ W) :
    OpOK x W S st ((Op.readD dd).apply x W st)
      (wOp (fun v => v.dirtyBit) [] dd (φcol (fun _ _ _ c => c) (fun _ _ _ _ => false)) false id) :=
  op_load_ok x W S st dd hW _ (st.dirty.getD st.da false) (fun m d hd => by
    rw [view_dirtyBit x hd]; simp only []; rw [show ({ absOf W st m with k := 2 } : Abs).dt = (absOf W st m).dt from rfl,
      absOf_dt_address W st m hda]; rfl)
end CS494.L1C
end

section
set_option autoImplicit false
namespace CS494.L1C
open CatalyticSorting494.Sorting
theorem idxop_rel (x : List Bool) (W S : ℕ) (st st' : St) (t : View → Bool) (rs : List ℕ) (φ : ColFn)
    (hrs : ∀ k ∈ rs, 16 ≤ k ∧ k < 64) (hrsl : rs.length ≤ 3)
    (b : Bool) (ht : ∀ m d, Repr (peakBound W S) { absOf W st m with k := 2 } d → t (d.view x) = b)
    (κ : ℕ → Bool) (hκ0 : κ 0 = b)
    (hκ : ∀ i, i < W → (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).2.2.2 = κ (i + 1))
    (hib : ∀ i, i < W → (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).2.1 = st'.ia.testBit i)
    (hdb : ∀ i, i < W → (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).2.2.1 = st'.da.testBit i)
    (hiaW : st'.ia < 2 ^ W) (hdaW : st'.da < 2 ^ W) (hw : st'.w = st.w) (hstk : st'.stk = st.stk)
    (hdy : st'.dirty = st.dirty) :
    OpOK x W S st st' (sweepOp t rs none φ [] none trB none id) := by
  intro d hr
  have h2 : 2 ∉ rs := fun h => by have := hrs 2 h; omega
  refine sweep_rel x W S st st' t rs none φ none id
    (fun k hk => ⟨by have := hrs k hk; omega, (hrs k hk).2⟩) hrsl
    (fun k hk => by cases hk) (fun k hk => by cases hk) b ht
    (fun m k i hk => ?_) (fun m i hi => ?_) (fun m i hi => ?_) hiaW hdaW
    (fun i => by rw [hw]; exact hr.ok_w i) hstk hdy d hr
  · simp only [reduceCtorEq, false_and, if_false]
    unfold trackBit; rw [hw, hstk]
  · rw [fRes_absOf W st m b rs φ h2 κ hκ0 hκ i hi, hib i hi]
  · rw [fRes_absOf W st m b rs φ h2 κ hκ0 hκ i hi, hdb i hi]
theorem op_setIA_ok (x : List Bool) (W S : ℕ) (st : St) (a : Wd) (hr0 : ∀ i, st.w i < 2 ^ W)
    (hda : st.da < 2 ^ W) :
    OpOK x W S st ((Op.setIA a).apply x W st)
      (sweepOp kF [16 + a.val] none (fun bs _ db c => (false, bs.headD false, db, c)) [] none trB none id) :=
  idxop_rel x W S st _ kF _ _ (by simp; omega) (by simp) false (fun _ _ _ => rfl) (fun _ => false) rfl
    (fun _ _ => rfl) (fun i hi => by simp [colIn1 _ _ _ _ hi, Op.apply]) (fun _ _ => rfl)
    (hr0 a) hda rfl rfl rfl
theorem op_setDA_ok (x : List Bool) (W S : ℕ) (st : St) (a : Wd) (hr0 : ∀ i, st.w i < 2 ^ W)
    (hia : st.ia < 2 ^ W) :
    OpOK x W S st ((Op.setDA a).apply x W st)
      (sweepOp kF [16 + a.val] none (fun bs ib _ c => (false, ib, bs.headD false, c)) [] none trB none id) :=
  idxop_rel x W S st _ kF _ _ (by simp; omega) (by simp) false (fun _ _ _ => rfl) (fun _ => false) rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i hi => by simp [colIn1 _ _ _ _ hi, Op.apply])
    hia (hr0 a) rfl rfl rfl
theorem op_incIA_ok (x : List Bool) (W S : ℕ) (st : St) (hda : st.da < 2 ^ W) :
    OpOK x W S st ((Op.incIA).apply x W st)
      (sweepOp kT [] none (fun _ ib db c => (false, xor ib c, db, ib && c)) [] none trB none id) :=
  idxop_rel x W S st _ kT _ _ (by simp) (by simp) true (fun _ _ _ => rfl) (cc st.ia 0 true) rfl
    (fun i hi => by simp [cc, maj])
    (fun i hi => by
      simp only [Op.apply]; rw [Nat.testBit_mod_two_pow, show st.ia + 1 = st.ia + 0 + (true).toNat from rfl,
        add_testBit]; simp [hi])
    (fun _ _ => rfl) (Nat.mod_lt _ (by positivity)) hda rfl rfl rfl
theorem op_incDA_ok (x : List Bool) (W S : ℕ) (st : St) (hia : st.ia < 2 ^ W) :
    OpOK x W S st ((Op.incDA).apply x W st)
      (sweepOp kT [] none (fun _ ib db c => (false, ib, xor db c, db && c)) [] none trB none id) :=
  idxop_rel x W S st _ kT _ _ (by simp) (by simp) true (fun _ _ _ => rfl) (cc st.da 0 true) rfl
    (fun i hi => by simp [cc, maj]) (fun _ _ => rfl)
    (fun i hi => by
      simp only [Op.apply]; rw [Nat.testBit_mod_two_pow, show st.da + 1 = st.da + 0 + (true).toNat from rfl,
        add_testBit]; simp [hi])
    hia (Nat.mod_lt _ (by positivity)) rfl rfl rfl
theorem hoare_ok (x : List Bool) (W S : ℕ) (st st' : St) (c : Code) (n : ℕ) (hn : n ≤ opCost W S)
    (hw : ∀ i, st'.w i < 2 ^ W) (hia : st'.ia < 2 ^ W) (hda : st'.da < 2 ^ W)
    (hs : st'.stk.length ≤ S) (hf : ∀ f ∈ st'.stk, f < 16)
    (h : 4 ≤ W → ∀ m, 1 ≤ m → m ≤ mBound W S → Hoare x c (Repr (peakBound W S) (absOf W st m))
      (fun d => ∃ m', 1 ≤ m' ∧ m' ≤ mBound W S ∧ Repr (peakBound W S) (absOf W st' m') d) n) :
    OpOK x W S st st' c := by
  intro d hr
  obtain ⟨m, hm1, hmM, hd⟩ := rel_repr hr
  obtain ⟨d', t, he, ⟨m', h1, h2, hq⟩, ht⟩ := h hr.W_pos m hm1 hmM d hd
  exact ⟨d', t, he, repr_rel hr.W_pos hw hia hda hs hf h1 h2 hq, le_trans ht hn⟩
def wrDC (a : Wd) : Code :=
  .seq (setKC (16 + a.val)) (.seq (brC (fun v => v.cleanBit) (stepC nS nS none (some true))
    (stepC nS nS none (some false))) (setKC 0))
theorem pos_absOf (W S : ℕ) (st : St) (m : ℕ) (k : ℕ) (hk : k < 64) :
    Pos (peakBound W S) { absOf W st m with k := k } :=
  ⟨hk, Nat.one_le_two_pow, by have := peak_ge W S; simp [absOf]; omega⟩
theorem op_writeD_ok (x : List Bool) (W S : ℕ) (st : St) (a : Wd) (hr0 : ∀ i, st.w i < 2 ^ W)
    (hia : st.ia < 2 ^ W) (hda : st.da < 2 ^ W) (hs : st.stk.length ≤ S) (hf : ∀ f ∈ st.stk, f < 16) :
    OpOK x W S st ((Op.writeD a).apply x W st) (wrDC a) := by
  refine hoare_ok x W S st _ _ 26 (by unfold opCost; nlinarith) hr0 hia hda hs hf (fun hW m hm1 hmM => ?_)
  have hp : Pos (peakBound W S) (absOf W st m) := pos_absOf W S st m 0 (by omega)
  have h1 := setK_abs x _ _ hp (16 + a.val)
  have hp1 : Pos (peakBound W S) { absOf W st m with k := 16 + a.val } := pos_absOf W S st m _ (by omega)
  obtain ⟨b, hb⟩ : ∃ b, b = decide (st.w a % 2 = 1) := ⟨_, rfl⟩
  have h2 := step_spec x _ _ hp1 nS nS none (some b)
  have h3 := brC_spec x _ _ hp1 (fun v => v.cleanBit) b (fun d hd => by
      rw [view_cleanBit x hd hp1]; simp [absOf, trackBit_word, hb, Nat.testBit_zero]; omega)
    (p := stepC nS nS none (some true)) (q := stepC nS nS none (some false))
    (Q := Repr _ (absStep { absOf W st m with k := 16 + a.val } nS nS none (some b))) (n := 1)
    (by cases b <;> exact h2)
  have hp2 : Pos (peakBound W S) (absStep { absOf W st m with k := 16 + a.val } nS nS none (some b)) :=
    ⟨by simp [absStep]; omega, hp1.hj, hp1.hB⟩
  have h4 := setK_abs x _ _ hp2 0
  refine (Hoare.seq h1 (Hoare.seq h3 h4)).mono (fun _ h => h) (fun d hd => ⟨m, hm1, hmM, ?_⟩) (by omega)
  have hlt : st.da < 2 ^ (W + 1) := lt_of_lt_of_le hda (Nat.pow_le_pow_right (by norm_num) (by omega))
  convert hd using 2 <;> simp [absStep, absOf, Op.apply, hb, address_eq, addrL_natBits, Nat.mod_eq_of_lt hlt]
  rfl
end CS494.L1C
end

section
set_option autoImplicit false
namespace CS494.L1C
open CatalyticSorting494.Sorting
def φz : ColFn := fun _ ib db _ => (false, ib, db, false)
def ψshr : ColFn := fun bs ib db c => (c, ib, db, bs.headD false)
def shrC (dd a : Wd) : Code := sweepOp kF [] none φz [16 + a.val] (some (16 + dd.val)) ψshr none id
theorem fC_z (a₁ : Abs) (h : a₁.T 2 0 = false) : ∀ i, fC [] φz a₁ i = false := by
  intro i; cases i with
  | zero => exact h
  | succ i => rfl
theorem op_shr_ok (x : List Bool) (W S : ℕ) (st : St) (dd a : Wd) :
    OpOK x W S st ((Op.shr dd a).apply x W st) (shrC dd a) := by
  intro d hr
  obtain ⟨m, hm1, hmM, hd⟩ := rel_repr hr
  have hW := hr.W_pos
  have hwa := hr.ok_w a
  set a₀ := absOf W st m with ha₀
  have hsp := sweepOp_spec x (peakBound W S) W (mBound W S) kF [] none φz [16 + a.val]
    (some (16 + dd.val)) ψshr none id (by simp) (by simp) (by simp) (by simp)
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp)
    (fun j hj m hm hjm => mBound_inc W S j m (by omega) hm hjm) (by have := peak_ge W S; omega)
    a₀ rfl rfl hm1 hmM (fun i => by simp [a₀, absOf, trackBit])
    (fun i => by simp [a₀, absOf, trackBit]) false (fun _ _ => rfl)
  obtain ⟨d', n, he, hq, hn⟩ := hsp d hd
  have hj1 : (swA1 a₀ false).j = 0 := by simp [swA1, a₀, absOf]
  have HF := fwd_closed [] none φz (swA1 a₀ false) W (by simp) (by simp) hj1 rfl rfl
    (by simp [swA1, a₀, absOf]) (by simp [swA1, a₀, absOf]) W le_rfl
  change FwdAt [] none φz (swA1 a₀ false) W (swA W [] none φz a₀ false) at HF
  have hfC := fC_z (swA1 a₀ false) (by simp [swA1, setT, a₀, absOf])
  have hAT : ∀ k i, k ≠ 2 → (swA W [] none φz a₀ false).T k i = trackBit W st k i := by
    intro k i hk; rw [HF.T]; simp only [fT]; split_ifs <;> simp_all [swA1, setT, a₀, absOf]
  have hAT2 : ∀ i, (swA W [] none φz a₀ false).T 2 i = false := by
    intro i; rw [HF.T]; simp only [fT]; split_ifs <;> simp_all [swA1, setT, a₀, absOf, trackBit]
  have hAic : ∀ i, (swA W [] none φz a₀ false).it.cells.getD i false = (natBits (W + 1) st.ia).getD i false := by
    intro i; rw [HF.ic]; split_ifs <;> simp [fRes, φz, fIb, swA1, a₀, absOf]
  have hAdc : ∀ i, (swA W [] none φz a₀ false).dt.cells.getD i false = (natBits (W + 1) st.da).getD i false := by
    intro i; rw [HF.dc]; split_ifs <;> simp [fRes, φz, fDb, swA1, a₀, absOf]
  set b₀ : Abs := { swA W [] none φz a₀ false with k := 1 } with hb₀
  have HB := bwd_closed [16 + a.val] (some (16 + dd.val)) ψshr b₀ W (by simp; omega) (by simp; omega) HF.j HF.ih HF.dh
    (by simp [b₀]; rw [HF.il]; simp [swA1, a₀, absOf]) (by simp [b₀]; rw [HF.dl]; simp [swA1, a₀, absOf])
    W le_rfl
  change BwdAt [16 + a.val] (some (16 + dd.val)) ψshr b₀ W W (swB W [] none φz [16 + a.val] (some (16 + dd.val)) ψshr a₀ false) at HB
  set Bf := swB W [] none φz [16 + a.val] (some (16 + dd.val)) ψshr a₀ false with hBf
  have hgC : ∀ s, s ≤ W → gC [16 + a.val] ψshr b₀ W s = if s = 0 then false else (st.w a).testBit (W - s) := by
    intro s
    induction s with
    | zero => intro _; simp only [gC, if_true, b₀]; exact hAT2 W
    | succ s ih =>
      intro hs
      simp only [gC, ψshr, List.map_cons, List.map_nil, List.headD_cons]
      simp only [b₀]; rw [hAT _ _ (by omega), trackBit_word]
      simp only [Nat.add_one_ne_zero, if_false]
      rw [show W - (s + 1) = W - s - 1 by omega]; simp; omega
  have hBj : Bf.j = 0 := by rw [HB.j]; simp
  have hFm : 1 ≤ Bf.m ∧ Bf.m ≤ mBound W S := by
    rw [HB.m]
    have hFG : FG W (mBound W S) (swA1 a₀ false) := by
      refine ⟨rfl, hm1, hmM, by simp [swA1, a₀, absOf], by simp [swA1, a₀, absOf], fun i => ?_⟩
      simp [swA1, setT, a₀, absOf, trackBit]
    obtain ⟨h1, _⟩ := fwd_iter W (mBound W S) [] none φz (by simp)
      (fun j hj m hm hjm => mBound_inc W S j m (by omega) hm hjm) (swA1 a₀ false) hFG W
      (by simp [swA1, a₀, absOf])
    exact ⟨h1.m1, h1.mM⟩
  set st' := (Op.shr dd a).apply x W st
  have hv : st.w a / 2 < 2 ^ W := by
    have := Nat.div_le_self (st.w a) 2; omega
  have hB2 : ∀ i, i ≠ 0 → Bf.T 2 i = false := by
    intro i hi; rw [HB.T]; simp only [bT, if_true, Nat.sub_self, if_neg hi]
    split_ifs
    · rfl
    · simp only [b₀]; exact hAT2 i
  have hBk : ∀ k i, k ≠ 2 → Bf.T k i =
      if 16 + dd.val = k ∧ i < W then (st.w a).testBit (i + 1) else trackBit W st k i := by
    intro k i hk; rw [HB.T]; simp only [bT, hk, if_false, Nat.sub_self, Nat.zero_le, true_and, Option.some.injEq]
    split_ifs with h
    · simp only [gRes, ψshr]
      rw [hgC _ (by omega)]
      by_cases hi1 : W - 1 - i = 0
      · rw [if_pos hi1, Nat.testBit_lt_two_pow (lt_of_lt_of_le hwa (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      · rw [if_neg hi1, show W - (W - 1 - i) = i + 1 by omega]
    · simp only [b₀]; exact hAT k i hk
  have hFeq : swF W [] none φz [16 + a.val] (some (16 + dd.val)) ψshr none id a₀ false = absOf W st' Bf.m := by
    refine abs_eq (fun k i => ?_) rfl hBj ?_ ?_ ?_
    · show setT Bf.T 2 Bf.j false k i = trackBit W st' k i
      rw [hBj]; simp only [setT, st', Op.apply]; rw [trackBit_set]
      by_cases hk : k = 2
      · subst hk; simp only [true_and]
        by_cases hi : i = 0
        · simp [hi, trackBit]; intro h; omega
        · rw [if_neg hi, hB2 i hi, if_neg (by omega)]; simp [trackBit]
      · simp only [hk, false_and, if_false]
        rw [hBk k i hk]
        by_cases hkd : k = 16 + dd.val
        · subst hkd; simp only [true_and, if_true]
          by_cases hi : i < W
          · simp [hi, Nat.testBit_div_two]
          · rw [if_neg hi, trackBit_word]; simp [hi]
        · rw [if_neg (fun h => hkd h.1.symm), if_neg hkd]
    · refine tape_eq ?_ (by simp only [swF]; rw [HB.ih]; simp)
      refine natBits_ext (by simp only [swF]; rw [HB.il]; simp [b₀]; rw [HF.il]; simp [swA1, a₀, absOf])
        (fun i hi => ?_)
      simp only [swF]; rw [HB.ic]
      have e : (if W - W ≤ i ∧ i < W then (gRes [16 + a.val] ψshr b₀ W (W - 1 - i)).2.1 else gIb b₀ i) =
          gIb b₀ i := by
        split_ifs with h
        · simp only [gRes, ψshr]; rw [show W - (W - 1 - i) - 1 = i by omega]
        · rfl
      rw [e]; simp only [gIb, b₀]; rw [hAic, natBits_getD]; simp [hi, st', Op.apply, St.set]
    · refine tape_eq ?_ (by simp only [swF]; rw [HB.dh]; simp)
      refine natBits_ext (by simp only [swF]; rw [HB.dl]; simp [b₀]; rw [HF.dl]; simp [swA1, a₀, absOf])
        (fun i hi => ?_)
      simp only [swF]; rw [HB.dc]
      have e : (if W - W ≤ i ∧ i < W then (gRes [16 + a.val] ψshr b₀ W (W - 1 - i)).2.2.1 else gDb b₀ i) =
          gDb b₀ i := by
        split_ifs with h
        · simp only [gRes, ψshr]; rw [show W - (W - 1 - i) - 1 = i by omega]
        · rfl
      rw [e]; simp only [gDb, b₀]; rw [hAdc, natBits_getD]; simp [hi, st', Op.apply, St.set]
    · simp only [swF]; rw [HB.dy]; simp only [b₀]; rw [HF.dy]; rfl
  refine ⟨d', n, he, ?_, le_trans hn (by simpa using opCost_ge W S 1 (by norm_num))⟩
  rw [hFeq] at hq
  refine repr_rel hW (fun i => ?_) hr.ok_ia hr.ok_da hr.ok_stk hr.ok_frames hFm.1 hFm.2 hq
  simp only [st', Op.apply, St.set]
  by_cases hi : i = dd
  · subst hi; simp [hv]
  · rw [Function.update_of_ne hi]; exact hr.ok_w i
end CS494.L1C
end

section
set_option autoImplicit false
namespace CS494.L1C
open CatalyticSorting494.Sorting
def mAt (m j : ℕ) : ℕ → ℕ
  | 0 => m
  | t + 1 => incM (mAt m j t) (j + t)
theorem mAt_spec (m j : ℕ) (hjm : j < 2 ^ m) (hm : 1 ≤ m) : ∀ t, j + t < 2 ^ (mAt m j t) ∧ 1 ≤ mAt m j t := by
  intro t
  induction t with
  | zero => exact ⟨by show j + 0 < 2 ^ m; omega, hm⟩
  | succ t ih =>
    refine ⟨?_, ?_⟩
    · have := (incL_natBits' (mAt m j t) (j + t) ih.1).2
      simp only [mAt]; omega
    · simp only [mAt]; have := (incM_le (mAt m j t) (j + t)).1; omega
theorem mAt_le (W S m j : ℕ) (hm : m ≤ mBound W S) (hm1 : 1 ≤ m) (hjm : j < 2 ^ m) :
    ∀ t, j + t ≤ W + S + 1 → mAt m j t ≤ mBound W S := by
  intro t
  induction t with
  | zero => intro _; exact hm
  | succ t ih =>
    intro ht
    exact mBound_inc W S (j + t) _ (by omega) (ih (by omega)) (mAt_spec m j hjm hm1 t).1
def walkF : Code := .loop (fun v => v.cleanBit) keepF incJC
theorem walkF_spec (x : List Bool) (B : ℕ) (a : Abs) (L M : ℕ) (hk : a.k < 64) (hjL : a.j ≤ L)
    (hT : ∀ i, a.j ≤ i → a.T a.k i = decide (i < L)) (hm1 : 1 ≤ a.m) (hjm : a.j < 2 ^ a.m)
    (hM : ∀ t, t ≤ L - a.j → mAt a.m a.j t ≤ M) (hB : 256 * (L + 2) ≤ B) :
    Hoare x walkF (Repr B a) (Repr B { a with j := L, m := mAt a.m a.j (L - a.j) })
      ((L - a.j) * (4 * M + 21) + 1) := by
  set n := L - a.j
  let s : ℕ → Abs := fun t => { a with j := a.j + t, m := mAt a.m a.j t }
  have hps : ∀ t, t ≤ n → Pos B (s t) := fun t ht =>
    ⟨hk, (mAt_spec a.m a.j hjm hm1 t).1, by simp [s]; omega⟩
  have := Hoare.loop (x := x) (t := fun v => v.cleanBit) (f := keepF) (p := incJC)
    (fun i d => i ≤ n ∧ Repr B (s (n - i)) d) (Repr B (s n)) (4 * M + 20)
    (fun d ⟨_, hd⟩ => by
      simp only [Nat.sub_zero] at hd
      refine ⟨?_, keep_repr x B _ (hps n le_rfl) d hd⟩
      rw [view_cleanBit x hd (hps n le_rfl)]; simp only [s]; rw [hT _ (by omega)]; simp; omega)
    (fun i => by
      intro d' ⟨d, ⟨hi, hd⟩, hd'⟩
      subst hd'
      have hk' := keep_repr x B _ (hps _ (by omega)) d hd
      have hb := incJ_abs x B _ (hps (n - (i + 1)) (by omega)) (mAt_spec a.m a.j hjm hm1 _).2 _ hk'
      obtain ⟨d₂, t, e, q, l⟩ := hb
      refine ⟨d₂, t, e, ⟨by omega, ?_⟩, ?_⟩
      · have e2 : n - i = n - (i + 1) + 1 := by omega
        rw [e2]; convert q using 2 <;> first | rfl | (simp [s]; omega)
      · have := hM (n - (i + 1)) (by omega); simp only [s] at l; omega)
    (fun i d ⟨hi, hd⟩ => by
      rw [view_cleanBit x hd (hps _ (by omega))]; simp only [s]; rw [hT _ (by omega)]; simp; omega) n
  refine this.mono (fun d hd => ⟨le_rfl, ?_⟩) (fun d hd => ?_) (le_of_eq (by ring))
  · simp only [Nat.sub_self, s]; convert hd using 2 <;> simp [mAt]
  · convert hd using 2; simp [s, n]; omega
def walkB : Code := .loop (fun v => !v.cleanBit) keepF decJC
theorem walkB_spec (x : List Bool) (B : ℕ) (a : Abs) (hk : a.k = 1) (hT : ∀ i, a.T 1 i = decide (i = 0))
    (hjm : a.j < 2 ^ a.m) (hB : 256 * (a.j + 2) ≤ B) :
    Hoare x walkB (Repr B a) (Repr B { a with j := 0 }) (a.j * (4 * a.m + 21) + 1) := by
  set n := a.j with hn
  let s : ℕ → Abs := fun t => { a with j := a.j - t }
  have hps : ∀ t, Pos B (s t) := fun t => ⟨by simp [s]; omega, by simp [s]; omega, by simp [s]; omega⟩
  have := Hoare.loop (x := x) (t := fun v => !v.cleanBit) (f := keepF) (p := decJC)
    (fun i d => i ≤ n ∧ Repr B (s (n - i)) d) (Repr B (s n)) (4 * a.m + 20)
    (fun d ⟨_, hd⟩ => by
      simp only [Nat.sub_zero] at hd
      refine ⟨?_, keep_repr x B _ (hps n) d hd⟩
      rw [view_cleanBit x hd (hps n)]; simp only [s, hk]; rw [hT]; simp; omega)
    (fun i => by
      intro d' ⟨d, ⟨hi, hd⟩, hd'⟩
      subst hd'
      have hk' := keep_repr x B _ (hps _) d hd
      have hb := decJ_abs x B _ (hps (n - (i + 1))) (by simp [s]; omega) _ hk'
      obtain ⟨d₂, t, e, q, l⟩ := hb
      refine ⟨d₂, t, e, ⟨by omega, ?_⟩, by simpa [s] using l⟩
      convert q using 2; simp [s]; omega)
    (fun i d ⟨hi, hd⟩ => by
      rw [view_cleanBit x hd (hps _)]; simp only [s, hk]; rw [hT]; simp; omega) n
  refine this.mono (fun d hd => ⟨le_rfl, ?_⟩) (fun d hd => ?_) (le_of_eq (by ring))
  · simp only [Nat.sub_self, s]; convert hd using 2; simp
  · convert hd using 2; simp [s, n]
def wrCol : List (ℕ × Bool) → Code
  | [] => stepC nS nS none none
  | (k, b) :: r => .seq (setKC k) (.seq (stepC nS nS (some b) none) (wrCol r))
def setCol (T : ℕ → ℕ → Bool) (j : ℕ) : List (ℕ × Bool) → ℕ → ℕ → Bool
  | [] => T
  | (k, b) :: r => setCol (setT T k j b) j r
def lastK : List (ℕ × Bool) → ℕ → ℕ
  | [], k => k
  | (k, _) :: r, _ => lastK r k
theorem wrCol_spec (x : List Bool) (B : ℕ) (r : List (ℕ × Bool)) (hr : ∀ p ∈ r, p.1 < 64) :
    ∀ a : Abs, Pos B a →
    Hoare x (wrCol r) (Repr B a) (Repr B { a with T := setCol a.T a.j r, k := lastK r a.k })
      (14 * r.length + 1) := by
  induction r with
  | nil =>
    intro a hp
    have := step_spec x B a hp nS nS none none
    rw [absStep_keep] at this
    simpa [setCol, lastK, wrCol] using this
  | cons p r ih =>
    intro a hp
    obtain ⟨k, b⟩ := p
    have hk : k < 64 := hr (k, b) (by simp)
    have h1 := setK_abs x B a hp k
    have hp1 : Pos B { a with k := k } := ⟨hk, hp.hj, hp.hB⟩
    have h2 := step_spec x B _ hp1 nS nS (some b) none
    have hp2 : Pos B (absStep { a with k := k } nS nS (some b) none) := ⟨by simp [absStep]; omega, hp.hj, hp.hB⟩
    have h3 := ih (fun q hq => hr q (by simp [hq])) _ hp2
    refine (Hoare.seq h1 (Hoare.seq h2 h3)).mono (fun _ h => h) (fun d hd => ?_) (by simp; omega)
    convert hd using 2 <;> simp [absStep, setCol, lastK]
theorem setCol_other (T : ℕ → ℕ → Bool) (j : ℕ) (r : List (ℕ × Bool)) (k i : ℕ)
    (h : ∀ p ∈ r, p.1 ≠ k ∨ i ≠ j) : setCol T j r k i = T k i := by
  induction r generalizing T with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨k', b⟩ := p
    simp only [setCol]
    rw [ih _ (fun q hq => h q (by simp [hq]))]
    have := h (k', b) (by simp)
    simp only [setT]
    rw [if_neg]; rintro ⟨h1, h2⟩; rcases this with h3 | h3 <;> simp_all
end CS494.L1C
end

section
set_option autoImplicit false
namespace CS494.L1C
open CatalyticSorting494.Sorting
theorem getD_append_single (l : List ℕ) (c i : ℕ) :
    (l ++ [c]).getD i 0 = if i < l.length then l.getD i 0 else if i = l.length then c else 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_append_right (by omega)]
    have : i - l.length ≠ 0 := by omega
    simp [List.getElem?_cons, this]
theorem trackBit_push (W : ℕ) (st : St) (c k i : ℕ) :
    trackBit W { st with stk := st.stk ++ [c] } k i =
      if i = st.stk.length ∧ 3 ≤ k ∧ k < 8 then (if k = 3 then true else c.testBit (k - 4))
      else trackBit W st k i := by
  unfold trackBit
  simp only [List.length_append, List.length_singleton, getD_append_single]
  by_cases hi : i = st.stk.length
  · subst hi
    split_ifs <;> simp_all <;> omega
  · by_cases hl : i < st.stk.length
    · split_ifs <;> simp_all <;> omega
    · split_ifs <;> simp_all <;> omega
def pushCol (c : ℕ) : List (ℕ × Bool) :=
  [(3, true), (4, c.testBit 0), (5, c.testBit 1), (6, c.testBit 2), (7, c.testBit 3)]
def pushC (c : ℕ) : Code :=
  .seq (setKC 3) (.seq walkF (.seq (wrCol (pushCol c)) (.seq (setKC 1) (.seq walkB (setKC 0)))))
theorem setCol_push (T : ℕ → ℕ → Bool) (L c k i : ℕ) :
    setCol T L (pushCol c) k i =
      if i = L ∧ 3 ≤ k ∧ k < 8 then (if k = 3 then true else c.testBit (k - 4)) else T k i := by
  simp only [pushCol, setCol, setT]
  by_cases hi : i = L
  · subst hi
    by_cases h3 : k = 3; · subst h3; simp
    by_cases h4 : k = 4; · subst h4; simp
    by_cases h5 : k = 5; · subst h5; simp
    by_cases h6 : k = 6; · subst h6; simp
    by_cases h7 : k = 7; · subst h7; simp
    simp [h3, h4, h5, h6, h7]; intro h; omega
  · simp [hi]
theorem op_push_ok (x : List Bool) (W S : ℕ) (st : St) (c : ℕ) (hc : c < 16) (hL : st.stk.length < S)
    (hr0 : ∀ i, st.w i < 2 ^ W) (hia : st.ia < 2 ^ W) (hda : st.da < 2 ^ W) (hf : ∀ f ∈ st.stk, f < 16) :
    OpOK x W S st ((Op.push c).apply x W st) (pushC c) := by
  refine hoare_ok x W S st _ _ (12 + (st.stk.length * (4 * mBound W S + 21) + 1) + 71 + 12 +
      (st.stk.length * (4 * mBound W S + 21) + 1) + 12) ?_ hr0 hia hda (by simp [Op.apply]; omega)
    (by simp [Op.apply]; intro f hf'; rcases hf' with h | h; exact hf f h; omega) (fun hW m hm1 hmM => ?_)
  · unfold opCost
    have : st.stk.length * (4 * mBound W S + 21) ≤ (W + S + 2) * (4 * mBound W S + 21) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  set L := st.stk.length with hLdef
  set M := mBound W S
  set B := peakBound W S
  have hPB := peak_ge W S
  set a₀ := absOf W st m
  have hp0 : Pos B a₀ := ⟨by simp [a₀, absOf], by simp [a₀, absOf], by simp [a₀, absOf]; omega⟩
  have h1 := setK_abs x B a₀ hp0 3
  set a₁ : Abs := { a₀ with k := 3 }
  have h2 := walkF_spec x B a₁ L M (by simp [a₁]) (by simp [a₁, a₀, absOf]) (fun i _ => by
      simp [a₁, a₀, absOf, trackBit, L]) hm1 (by simp [a₁, a₀, absOf])
    (fun t ht => mAt_le W S m 0 hmM hm1 (Nat.one_le_two_pow) t (by simp [a₁, a₀, absOf] at ht; omega))
    (by omega)
  have ej : a₁.j = 0 := rfl
  have em : a₁.m = m := rfl
  rw [ej, em, Nat.sub_zero] at h2
  set m₂ := mAt m 0 L
  have hm₂ := mAt_spec m 0 Nat.one_le_two_pow hm1 L
  have hm₂M : m₂ ≤ M := mAt_le W S m 0 hmM hm1 Nat.one_le_two_pow L (by omega)
  set a₂ : Abs := { a₁ with j := L, m := m₂ }
  have hp2 : Pos B a₂ := ⟨by simp [a₂, a₁], by simpa [a₂] using hm₂.1, by simp [a₂]; omega⟩
  have h3 := wrCol_spec x B (pushCol c) (by simp [pushCol]) a₂ hp2
  set a₃ : Abs := { a₂ with T := setCol a₂.T a₂.j (pushCol c), k := lastK (pushCol c) a₂.k }
  have hp3 : Pos B a₃ := ⟨by simp [a₃, pushCol, lastK], hp2.hj, hp2.hB⟩
  have h4 := setK_abs x B a₃ hp3 1
  set a₄ : Abs := { a₃ with k := 1 }
  have h5 := walkB_spec x B a₄ rfl (fun i => by
      simp only [a₄, a₃, a₂, a₁, a₀]; rw [setCol_push]; simp [absOf, trackBit]) hp2.hj (by simp [a₄, a₃, a₂]; omega)
  set a₅ : Abs := { a₄ with j := 0 }
  have hp5 : Pos B a₅ := ⟨by simp [a₅, a₄], by simp [a₅, a₄, a₃, a₂], by simp [a₅]; omega⟩
  have h6 := setK_abs x B a₅ hp5 0
  refine (Hoare.seq h1 (Hoare.seq h2 (Hoare.seq h3 (Hoare.seq h4 (Hoare.seq h5 h6))))).mono (fun _ h => h)
    (fun d hd => ⟨m₂, hm₂.2, hm₂M, ?_⟩) ?_
  · convert hd using 2
    · simp only [a₅, a₄, a₃, a₂, a₁, a₀, absOf, Op.apply]
      funext k i
      rw [trackBit_push, setCol_push]
    all_goals simp [a₅, a₄, a₃, a₂, a₁, a₀, absOf, Op.apply]
  · have : a₄.j * (4 * a₄.m + 21) ≤ L * (4 * M + 21) := by
      simp only [a₄, a₃, a₂]; exact Nat.mul_le_mul_left _ (by omega)
    simp only [pushCol, List.length_cons, List.length_nil] at this ⊢
    omega
end CS494.L1C
end

section
set_option autoImplicit false
namespace CS494.L1C
open CatalyticSorting494.Sorting
def popCol : List (ℕ × Bool) := [(3, false), (4, false), (5, false), (6, false), (7, false)]
def stB (b : Bool) : Code := stepC nS nS (some b) none
def wrBits (b0 b1 b2 b3 : Bool) : Code :=
  .seq (stB b0) (.seq incJC (.seq (stB b1) (.seq incJC (.seq (stB b2) (.seq incJC (.seq (stB b3)
    (.seq decJC (.seq decJC (.seq decJC (setKC 0))))))))))
def set4 (T : ℕ → ℕ → Bool) (k : ℕ) (b0 b1 b2 b3 : Bool) : ℕ → ℕ → Bool :=
  setT (setT (setT (setT T k 0 b0) k 1 b1) k 2 b2) k 3 b3
theorem mAt_mono (m j : ℕ) : ∀ t t', t ≤ t' → mAt m j t ≤ mAt m j t' := by
  intro t t' h
  induction t' with
  | zero => have : t = 0 := by omega
            subst this; exact le_rfl
  | succ t' ih =>
    rcases Nat.lt_or_ge t (t' + 1) with h1 | h1
    · have := ih (by omega); have := (incM_le (mAt m j t') (j + t')).1; simp only [mAt]; omega
    · have : t = t' + 1 := by omega
      subst this; exact le_rfl
theorem wrBits_spec (x : List Bool) (B M : ℕ) (a : Abs) (b0 b1 b2 b3 : Bool) (hk : a.k < 64) (hj : a.j = 0)
    (hm1 : 1 ≤ a.m) (hM : mAt a.m 0 3 ≤ M) (hB : 256 * 5 ≤ B) :
    Hoare x (wrBits b0 b1 b2 b3) (Repr B a)
      (Repr B { a with T := set4 a.T a.k b0 b1 b2 b3, k := 0, m := mAt a.m 0 3 }) (24 * M + 136) := by
  have hs := mAt_spec a.m 0 (Nat.two_pow_pos _) hm1
  have hmono : ∀ t, t ≤ 3 → mAt a.m 0 t ≤ M := fun t ht => le_trans (mAt_mono _ _ t 3 ht) hM
  let s : ℕ → (ℕ → ℕ → Bool) → Abs := fun t T => { a with T := T, j := t, m := mAt a.m 0 t }
  have hp : ∀ t T, t ≤ 3 → Pos B (s t T) := fun t T ht => ⟨hk, by simpa [s] using (hs t).1, by simp [s]; omega⟩
  have hstep : ∀ t T b, t ≤ 3 → Hoare x (stB b) (Repr B (s t T)) (Repr B (s t (setT T a.k t b))) 1 := by
    intro t T b ht
    have := step_spec x B (s t T) (hp t T ht) nS nS (some b) none
    refine this.mono (fun _ h => h) (fun d hd => ?_) le_rfl
    convert hd using 2; simp [absStep, s]
  have hinc : ∀ t T, t < 3 → Hoare x incJC (Repr B (s t T)) (Repr B (s (t + 1) T)) (4 * M + 20) := by
    intro t T ht
    have := incJ_abs x B (s t T) (hp t T (by omega)) (hs t).2
    refine this.mono (fun _ h => h) (fun d hd => ?_) (by have := hmono t (by omega); simp [s]; omega)
    convert hd using 2 <;> simp [s, mAt]
  have hdec : ∀ t T, 1 ≤ t → t ≤ 3 → Hoare x decJC (Repr B (s t T)) (Repr B { s t T with j := t - 1 }) (4 * M + 20) := by
    intro t T h1 h3
    have := decJ_abs x B (s t T) (hp t T h3) (by simp [s]; omega)
    exact this.mono (fun _ h => h) (fun _ h => h) (by have := hmono t h3; simp [s]; omega)
  have e0 : s 0 a.T = a := by
    simp only [s, mAt]; obtain ⟨⟩ := a; simp only at hj; subst hj; rfl
  have hp3 : ∀ T j, j ≤ 3 → Pos B { s 3 T with j := j } := fun T j hj3 =>
    ⟨hk, show j < 2 ^ mAt a.m 0 3 from by have := (hs 3).1; omega, show 256 * (j + 2) ≤ B by omega⟩
  set T1 := setT a.T a.k 0 b0
  set T2 := setT T1 a.k 1 b1
  set T3 := setT T2 a.k 2 b2
  set T4 := setT T3 a.k 3 b3
  have q1 := hstep 0 a.T b0 (by omega)
  have q2 := hinc 0 T1 (by omega)
  have q3 := hstep 1 T1 b1 (by omega)
  have q4 := hinc 1 T2 (by omega)
  have q5 := hstep 2 T2 b2 (by omega)
  have q6 := hinc 2 T3 (by omega)
  have q7 := hstep 3 T3 b3 (by omega)
  have q8 := hdec 3 T4 (by omega) (by omega)
  have q9 : Hoare x decJC (Repr B { s 3 T4 with j := 2 }) (Repr B { s 3 T4 with j := 1 }) (4 * M + 20) := by
    have := decJ_abs x B { s 3 T4 with j := 2 } (hp3 T4 2 (by omega)) (by simp)
    exact this.mono (fun _ h => h) (fun _ h => h) (by have := hmono 3 le_rfl; simp [s]; omega)
  have q10 : Hoare x decJC (Repr B { s 3 T4 with j := 1 }) (Repr B { s 3 T4 with j := 0 }) (4 * M + 20) := by
    have := decJ_abs x B { s 3 T4 with j := 1 } (hp3 T4 1 (by omega)) (by simp)
    exact this.mono (fun _ h => h) (fun _ h => h) (by have := hmono 3 le_rfl; simp [s]; omega)
  have q11 := setK_abs x B { s 3 T4 with j := 0 } (hp3 T4 0 (by omega)) 0
  have := Hoare.seq q1 (Hoare.seq q2 (Hoare.seq q3 (Hoare.seq q4 (Hoare.seq q5 (Hoare.seq q6 (Hoare.seq q7
    (Hoare.seq q8 (Hoare.seq q9 (Hoare.seq q10 q11)))))))))
  refine this.mono (fun d h => by rw [e0]; exact h) (fun d hd => ?_) (by omega)
  convert hd using 2 <;> simp [s, set4, T4, T3, T2, T1]
theorem getD_dropLast (l : List ℕ) (i : ℕ) (hi : i < l.length - 1) : l.dropLast.getD i 0 = l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_dropLast]; simp [hi]
theorem getD_last (l : List ℕ) (h : l ≠ []) : l.getD (l.length - 1) 0 = l.getLastD 0 := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]; simp [List.getD_eq_getElem?_getD]
theorem trackBit_pop (W : ℕ) (s : St) (k i : ℕ) :
    trackBit W { s with stk := s.stk.dropLast } k i =
      if i = s.stk.length - 1 ∧ 3 ≤ k ∧ k < 8 then false else trackBit W s k i := by
  unfold trackBit
  simp only [List.length_dropLast]
  by_cases hi : i < s.stk.length - 1
  · rw [getD_dropLast _ _ hi]; split_ifs <;> simp_all <;> omega
  · split_ifs <;> simp_all <;> omega
theorem setCol_pop (T : ℕ → ℕ → Bool) (j k i : ℕ) :
    setCol T j popCol k i = if i = j ∧ 3 ≤ k ∧ k < 8 then false else T k i := by
  simp only [popCol, setCol, setT]
  by_cases hi : i = j
  · subst hi
    by_cases h3 : k = 3; · subst h3; simp
    by_cases h4 : k = 4; · subst h4; simp
    by_cases h5 : k = 5; · subst h5; simp
    by_cases h6 : k = 6; · subst h6; simp
    by_cases h7 : k = 7; · subst h7; simp
    simp [h3, h4, h5, h6, h7]; intro h; omega
  · simp [hi]
def popK (d : Wd) (bs : List Bool) : Code :=
  .seq (wrCol popCol) (.seq (setKC 1) (.seq walkB (.seq (setKC (16 + d.val))
    (wrBits (bs.getD 0 false) (bs.getD 1 false) (bs.getD 2 false) (bs.getD 3 false)))))
def popS (d : Wd) : Code := .seq (setKC 3) (.seq walkF (.seq decJC (readTree [4, 5, 6, 7] (popK d))))
theorem set4_pop (W : ℕ) (st : St) (d : Wd) (f : ℕ) (hW : 4 ≤ W) (hf : f < 16) (hne : st.stk ≠ [])
    (hl : st.stk.getLastD 0 = f) (h0 : st.w d = 0) (k i : ℕ) :
    set4 (setCol (trackBit W st) (st.stk.length - 1) popCol) (16 + d.val)
      (trackBit W st 4 (st.stk.length - 1)) (trackBit W st 5 (st.stk.length - 1))
      (trackBit W st 6 (st.stk.length - 1)) (trackBit W st 7 (st.stk.length - 1)) k i =
    trackBit W { st.set d f with stk := st.stk.dropLast } k i := by
  have hb : ∀ q, 4 ≤ q → q < 8 → trackBit W st q (st.stk.length - 1) = f.testBit (q - 4) := by
    intro q h1 h2
    have hlen : 0 < st.stk.length := List.length_pos_of_ne_nil hne
    unfold trackBit
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [getD_last _ hne, hl]; simp; omega
  rw [hb 4 (by omega) (by omega), hb 5 (by omega) (by omega), hb 6 (by omega) (by omega),
    hb 7 (by omega) (by omega)]
  rw [show ({ st.set d f with stk := st.stk.dropLast } : St) =
    { (st.set d f) with stk := (st.set d f).stk.dropLast } from rfl, trackBit_pop, trackBit_set]
  simp only [set4, setT, setCol_pop]
  have hst : (st.set d f).stk = st.stk := rfl
  rw [hst]
  by_cases hk : k = 16 + d.val
  · subst hk
    have e1 : ¬ (i = st.stk.length - 1 ∧ 3 ≤ 16 + d.val ∧ 16 + d.val < 8) := by omega
    rw [if_neg e1, if_pos rfl]
    have : trackBit W st (16 + d.val) i = false := by rw [trackBit_word, h0]; simp
    have hk8 : ¬ (16 + d.val < 8) := by omega
    by_cases hi0 : i = 0; · subst hi0; simp [hk8]; omega
    by_cases hi1 : i = 1; · subst hi1; simp [hk8]; omega
    by_cases hi2 : i = 2; · subst hi2; simp [hk8]; omega
    by_cases hi3 : i = 3; · subst hi3; simp [hk8]; omega
    simp [hi0, hi1, hi2, hi3, this, hk8]
    intro _
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hf (by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)))
  · simp [hk]
theorem getLastD_mem (l : List ℕ) (h : l ≠ []) : l.getLastD 0 ∈ l := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast h]; exact List.getLast_mem h
theorem popS_spec (x : List Bool) (W S : ℕ) (st : St) (d : Wd) (hW : 4 ≤ W) (hne : st.stk ≠ [])
    (hL : st.stk.length ≤ S) (hf : ∀ f ∈ st.stk, f < 16) (h0 : st.w d = 0) (m : ℕ) (hm1 : 1 ≤ m)
    (hmM : m ≤ mBound W S) :
    Hoare x (popS d) (Repr (peakBound W S) (absOf W st m))
      (fun d' => ∃ m', 1 ≤ m' ∧ m' ≤ mBound W S ∧
        Repr (peakBound W S) (absOf W { st.set d (st.stk.getLastD 0) with stk := st.stk.dropLast } m') d')
      (12 + (st.stk.length * (4 * mBound W S + 21) + 1) + (4 * mBound W S + 20) +
        (71 + 12 + (st.stk.length * (4 * mBound W S + 21) + 1) + 12 + (24 * mBound W S + 136) + 13 * 4)) := by
  set L := st.stk.length with hLdef
  have hL1 : 1 ≤ L := List.length_pos_of_ne_nil hne
  set M := mBound W S
  set B := peakBound W S
  have hPB := peak_ge W S
  set a₀ := absOf W st m
  have hp0 : Pos B a₀ := ⟨by simp [a₀, absOf], by simp [a₀, absOf], by simp [a₀, absOf]; omega⟩
  have h1 := setK_abs x B a₀ hp0 3
  set a₁ : Abs := { a₀ with k := 3 }
  have h2 := walkF_spec x B a₁ L M (by simp [a₁]) (by simp [a₁, a₀, absOf]) (fun i _ => by
      simp [a₁, a₀, absOf, trackBit, L]) hm1 (by simp [a₁, a₀, absOf])
    (fun t ht => mAt_le W S m 0 hmM hm1 (Nat.one_le_two_pow) t (by simp [a₁, a₀, absOf] at ht; omega))
    (by omega)
  have ej : a₁.j = 0 := rfl
  have em : a₁.m = m := rfl
  rw [ej, em, Nat.sub_zero] at h2
  set m₂ := mAt m 0 L
  have hm₂ := mAt_spec m 0 Nat.one_le_two_pow hm1 L
  have hm₂M : m₂ ≤ M := mAt_le W S m 0 hmM hm1 Nat.one_le_two_pow L (by omega)
  set a₂ : Abs := { a₁ with j := L, m := m₂ }
  have hp2 : Pos B a₂ := ⟨by simp [a₂, a₁], by simpa [a₂] using hm₂.1, by simp [a₂]; omega⟩
  have h3 := decJ_abs x B a₂ hp2 (by simp [a₂]; omega)
  set a₃ : Abs := { a₂ with j := a₂.j - 1 }
  have hp3 : ∀ k', k' < 64 → Pos B { a₃ with k := k' } := fun k' hk' =>
    ⟨hk', show L - 1 < 2 ^ mAt m 0 L from by have := hm₂.1; omega, show 256 * (L - 1 + 2) ≤ B from by omega⟩
  have hT3 : ∀ k i, a₃.T k i = trackBit W st k i := fun _ _ => rfl
  have hj3 : a₃.j = L - 1 := rfl
  set Q := fun d' => ∃ m', 1 ≤ m' ∧ m' ≤ M ∧
    Repr B (absOf W { st.set d (st.stk.getLastD 0) with stk := st.stk.dropLast } m') d'
  have h4 : Hoare x (readTree [4, 5, 6, 7] (popK d)) (Repr B a₃) Q
      (71 + 12 + (L * (4 * M + 21) + 1) + 12 + (24 * M + 136) + 13 * 4) := by
    refine readTree_spec x B Q _ [4, 5, 6, 7] (popK d) a₃ (hp3 a₃.k (by simp [a₃, a₂, a₁]))
      (by simp) (fun k' hk' => ?_)
    simp only [List.map_cons, List.map_nil, hT3, hj3, List.getD_cons_zero, List.getD_cons_succ]
    have g1 := wrCol_spec x B popCol (by simp [popCol]) _ (hp3 k' hk')
    set a₄ : Abs := { ({ a₃ with k := k' } : Abs) with
      T := setCol ({ a₃ with k := k' } : Abs).T ({ a₃ with k := k' } : Abs).j popCol,
      k := lastK popCol ({ a₃ with k := k' } : Abs).k }
    have hp4 : Pos B a₄ := ⟨by simp [a₄, popCol, lastK], (hp3 k' hk').hj, (hp3 k' hk').hB⟩
    have g2 := setK_abs x B a₄ hp4 1
    set a₅ : Abs := { a₄ with k := 1 }
    have g3 := walkB_spec x B a₅ rfl (fun i => by
        simp only [a₅, a₄]; rw [setCol_pop]; simp [a₃, a₂, a₁, a₀, absOf, trackBit])
      hp4.hj (by simp [a₅, a₄, a₃, a₂]; omega)
    set a₆ : Abs := { a₅ with j := 0 }
    have hp6 : Pos B a₆ := ⟨by simp [a₆, a₅], by simp [a₆], by simp [a₆]; omega⟩
    have g4 := setK_abs x B a₆ hp6 (16 + d.val)
    set a₇ : Abs := { a₆ with k := 16 + d.val }
    have hm7 : a₇.m = m₂ := rfl
    have g5 := wrBits_spec x B M a₇ (trackBit W st 4 (L - 1)) (trackBit W st 5 (L - 1))
      (trackBit W st 6 (L - 1)) (trackBit W st 7 (L - 1)) (by simp [a₇]; omega) rfl (by rw [hm7]; exact hm₂.2)
      (by rw [hm7]; exact mAt_le W S m₂ 0 hm₂M hm₂.2 (Nat.one_le_two_pow) 3 (by omega)) (by omega)
    refine (Hoare.seq g1 (Hoare.seq g2 (Hoare.seq g3 (Hoare.seq g4 g5)))).mono (fun _ h => h)
      (fun dd hd => ⟨mAt m₂ 0 3, (mAt_spec m₂ 0 Nat.one_le_two_pow hm₂.2 3).2,
        mAt_le W S m₂ 0 hm₂M hm₂.2 Nat.one_le_two_pow 3 (by omega), ?_⟩) ?_
    · convert hd using 2
      · simp only [a₇, a₆, a₅, a₄, a₃, a₂, a₁, a₀, absOf]
        funext k i
        rw [← set4_pop W st d _ hW (hf _ (getLastD_mem _ hne)) hne rfl h0 k i]
      all_goals simp [a₇, a₆, a₅, a₄, a₃, a₂, a₁, a₀, absOf, St.set]
    · have : a₅.j * (4 * a₅.m + 21) ≤ L * (4 * M + 21) := by
        simp only [a₅, a₄, a₃, a₂]; exact Nat.mul_le_mul (by omega) (by omega)
      simp only [popCol, List.length_cons, List.length_nil] at this ⊢
      omega
  refine (Hoare.seq h1 (Hoare.seq h2 (Hoare.seq h3 h4))).mono (fun _ h => h) (fun _ h => h) ?_
  simp only [a₂]; omega
def popC (d : Wd) : Code :=
  .seq (wOp kF [] d (φcol (fun _ _ _ _ => false) (fun _ _ _ c => c)) false id) (popS d)
theorem op_pop_ok (x : List Bool) (W S : ℕ) (st : St) (d : Wd) (hne : st.stk ≠ []) :
    OpOK x W S st ((Op.pop d).apply x W st) (popC d) := by
  intro dc hr
  have hW := hr.W_pos
  obtain ⟨d1, n1, e1, r1, c1⟩ := wordop_relc x W S st kF [] (φcol (fun _ _ _ _ => false) (fun _ _ _ c => c)) d false id 0 (by positivity) (by simp) (by simp)
    false (fun _ _ _ => rfl) (fun _ => false) rfl (fun i hi => rfl) (fun i hi _ => by simp [φcol])
    (fun h => by cases h) (fun _ _ => rfl) (fun _ _ => rfl) dc hr
  obtain ⟨m, hm1, hmM, hd1⟩ := rel_repr r1
  have hne' : (st.set d 0).stk ≠ [] := hne
  have hL : (st.set d 0).stk.length ≤ S := hr.ok_stk
  have hf : ∀ f ∈ (st.set d 0).stk, f < 16 := hr.ok_frames
  have h0 : (st.set d 0).w d = 0 := by simp [St.set]
  obtain ⟨d2, n2, e2, ⟨m', h1, h2, q⟩, c2⟩ :=
    popS_spec x W S (st.set d 0) d hW hne' hL hf h0 m hm1 hmM d1 hd1
  have heq : ({ (st.set d 0).set d ((st.set d 0).stk.getLastD 0) with stk := (st.set d 0).stk.dropLast } : St) =
      (Op.pop d).apply x W st := by
    simp [St.set, Op.apply]
  rw [heq] at q
  have hfl : st.stk.getLastD 0 < 16 := hr.ok_frames _ (getLastD_mem _ hne)
  have h16 : 16 ≤ 2 ^ W := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  refine ⟨d2, n1 + n2, Exec.seq e1 e2, repr_rel hW (fun i => ?_) hr.ok_ia hr.ok_da ?_ ?_ h1 h2 q, ?_⟩
  · simp only [Op.apply, St.set]
    by_cases hi : i = d
    · subst hi; simp only [Function.update_self]; omega
    · rw [Function.update_of_ne hi]; exact hr.ok_w i
  · simp only [Op.apply, List.length_dropLast]; have := hr.ok_stk; omega
  · intro f hfm; simp only [Op.apply] at hfm; exact hr.ok_frames f (List.mem_of_mem_dropLast hfm)
  · have hS := hr.ok_stk
    simp only [swCost, List.length_nil] at c1
    unfold opCost
    set M := mBound W S
    have e3 : (st.set d 0).stk.length = st.stk.length := rfl
    rw [e3] at c2
    have : st.stk.length * (4 * M + 21) ≤ S * (4 * M + 21) := Nat.mul_le_mul_right _ hS
    nlinarith
end CS494.L1C
end

section
set_option autoImplicit false
namespace CS494.L1C
open CatalyticSorting494.Sorting
def opCode : Op → Code
  | .zero d => wOp kF [] d (φcol (fun _ _ _ _ => false) (fun _ _ _ c => c)) false id
  | .inc d => wOp (fun _ => true) [16 + d.val] d (φar (fun bs => bs.headD false) (fun _ => false) true) false id
  | .dec d => wOp (fun _ => false) [16 + d.val] d (φar (fun bs => bs.headD false) (fun _ => true) true) false id
  | .add d a b => wOp (fun _ => false) [16 + a.val, 16 + b.val] d
      (φar (fun bs => bs.headD false) (fun bs => bs.tail.headD false) true) false id
  | .sub d a b => wOp (fun _ => true) [16 + a.val, 16 + b.val] d
      (φar (fun bs => bs.headD false) (fun bs => !bs.tail.headD false) true) false id
  | .copy d a => wOp kF [16 + a.val] d (φcol (fun bs _ _ _ => bs.headD false) (fun _ _ _ c => c)) false id
  | .shl d a => wOp kF [16 + a.val] d (φcol (fun _ _ _ c => c) (fun bs _ _ _ => bs.headD false)) false id
  | .shr d a => shrC d a
  | .band d a b => wOp kF [16 + a.val, 16 + b.val] d
      (φcol (fun bs _ _ _ => (bs.headD false) && (bs.tail.headD false)) (fun _ _ _ c => c)) false id
  | .bor d a b => wOp kF [16 + a.val, 16 + b.val] d
      (φcol (fun bs _ _ _ => (bs.headD false) || (bs.tail.headD false)) (fun _ _ _ c => c)) false id
  | .bxor d a b => wOp kF [16 + a.val, 16 + b.val] d
      (φcol (fun bs _ _ _ => xor (bs.headD false) (bs.tail.headD false)) (fun _ _ _ c => c)) false id
  | .lt d a b => wOp kT [16 + a.val, 16 + b.val] d
      (φar (fun bs => bs.headD false) (fun bs => !bs.tail.headD false) false) true (fun c => !c)
  | .eqz d a => wOp kF [16 + a.val] d (φcol (fun _ _ _ _ => false) (fun bs _ _ c => c || bs.headD false)) true
      (fun c => if true then !c else c)
  | .nez d a => wOp kF [16 + a.val] d (φcol (fun _ _ _ _ => false) (fun bs _ _ c => c || bs.headD false)) true
      (fun c => if false then !c else c)
  | .setIA a => sweepOp kF [16 + a.val] none (fun bs _ db c => (false, bs.headD false, db, c)) [] none trB none id
  | .getIA d => wOp kF [] d (φcol (fun _ ib _ _ => ib) (fun _ _ _ c => c)) false id
  | .incIA => sweepOp kT [] none (fun _ ib db c => (false, xor ib c, db, ib && c)) [] none trB none id
  | .setDA a => sweepOp kF [16 + a.val] none (fun bs ib _ c => (false, ib, bs.headD false, c)) [] none trB none id
  | .getDA d => wOp kF [] d (φcol (fun _ _ db _ => db) (fun _ _ _ c => c)) false id
  | .incDA => sweepOp kT [] none (fun _ ib db c => (false, ib, xor db c, db && c)) [] none trB none id
  | .readIn d => wOp (fun v => v.inputBit) [] d (φcol (fun _ _ _ c => c) (fun _ _ _ _ => false)) false id
  | .readD d => wOp (fun v => v.dirtyBit) [] d (φcol (fun _ _ _ c => c) (fun _ _ _ _ => false)) false id
  | .writeD a => wrDC a
  | .push c => pushC c
  | .pop d => popC d
theorem opCode_ok (x : List Bool) (W S : ℕ) (st : St) (o : Op) (hv : o.Valid S st) :
    OpOK x W S st (o.apply x W st) (opCode o) := by
  intro d hr
  have hW : 1 ≤ W := by have := hr.W_pos; omega
  have hr0 := hr.ok_w
  cases o with
  | zero dd => exact op_zero_ok x W S st dd d hr
  | inc dd => exact op_inc_ok x W S st dd d hr
  | dec dd => exact op_dec_ok x W S st dd d hr
  | add dd a b => exact op_add_ok x W S st dd a b d hr
  | sub dd a b => exact op_sub_ok x W S st dd a b (hr0 b) d hr
  | copy dd a => exact op_copy_ok x W S st dd a d hr
  | shl dd a => exact op_shl_ok x W S st dd a d hr
  | shr dd a => exact op_shr_ok x W S st dd a d hr
  | band dd a b => exact op_band_ok x W S st dd a b hr0 d hr
  | bor dd a b => exact op_bor_ok x W S st dd a b hr0 d hr
  | bxor dd a b => exact op_bxor_ok x W S st dd a b hr0 d hr
  | lt dd a b => exact op_lt_ok x W S st dd a b hW hr0 d hr
  | eqz dd a =>
    have := op_eqz_ok x W S st dd a hW hr0 true d hr
    have e : (if (st.w a = 0) = (true = true) then 1 else 0 : ℕ) = if st.w a = 0 then 1 else 0 := by
      by_cases h : st.w a = 0 <;> simp [h]
    rw [e] at this
    exact this
  | nez dd a =>
    have := op_eqz_ok x W S st dd a hW hr0 false d hr
    have e : (if (st.w a = 0) = (false = true) then 1 else 0 : ℕ) = if st.w a = 0 then 0 else 1 := by
      by_cases h : st.w a = 0 <;> simp [h]
    rw [e] at this
    exact this
  | setIA a => exact op_setIA_ok x W S st a hr0 hr.ok_da d hr
  | getIA dd => exact op_getIA_ok x W S st dd d hr
  | incIA => exact op_incIA_ok x W S st hr.ok_da d hr
  | setDA a => exact op_setDA_ok x W S st a hr0 hr.ok_ia d hr
  | getDA dd => exact op_getDA_ok x W S st dd d hr
  | incDA => exact op_incDA_ok x W S st hr.ok_ia d hr
  | readIn dd => exact op_readIn_ok x W S st dd hW hr.ok_ia d hr
  | readD dd => exact op_readD_ok x W S st dd hW hr.ok_da d hr
  | writeD a => exact op_writeD_ok x W S st a hr0 hr.ok_ia hr.ok_da hr.ok_stk hr.ok_frames d hr
  | push c => exact op_push_ok x W S st c hv.1 hv.2 hr0 hr.ok_ia hr.ok_da hr.ok_frames d hr
  | pop dd => exact op_pop_ok x W S st dd hv d hr
def StOK (W S : ℕ) (st : St) : Prop :=
  4 ≤ W ∧ (∀ i, st.w i < 2 ^ W) ∧ st.ia < 2 ^ W ∧ st.da < 2 ^ W ∧ st.stk.length ≤ S ∧ ∀ f ∈ st.stk, f < 16
def RelK (W S : ℕ) (kk : Wd) (st : St) (d : DC) : Prop :=
  StOK W S st ∧ ∃ m, 1 ≤ m ∧ m ≤ mBound W S ∧ Repr (peakBound W S) { absOf W st m with k := 16 + kk.val } d
theorem toK (x : List Bool) (W S : ℕ) (st : St) (kk : Wd) :
    Hoare x (setKC (16 + kk.val)) (Rel W S st) (RelK W S kk st) 12 := by
  intro d hr
  obtain ⟨m, hm1, hmM, hd⟩ := rel_repr hr
  have hp : Pos (peakBound W S) (absOf W st m) :=
    ⟨by simp [absOf], by simp [absOf], by have := peak_ge W S; simp [absOf]; omega⟩
  obtain ⟨d', t, e, q, l⟩ := setK_abs x _ _ hp (16 + kk.val) d hd
  exact ⟨d', t, e, ⟨⟨hr.W_pos, hr.ok_w, hr.ok_ia, hr.ok_da, hr.ok_stk, hr.ok_frames⟩, m, hm1, hmM, q⟩, l⟩
theorem fromK (x : List Bool) (W S : ℕ) (st : St) (kk : Wd) :
    Hoare x (setKC 0) (RelK W S kk st) (Rel W S st) 12 := by
  intro d ⟨ok, m, hm1, hmM, hd⟩
  obtain ⟨d', t, e, q, l⟩ := setK_abs x _ _ (pos_absOf W S st m _ (by omega)) 0 d hd
  refine ⟨d', t, e, repr_rel ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2 hm1 hmM ?_, l⟩
  convert q using 2 <;> simp [absOf]
theorem testK (x : List Bool) (W S : ℕ) (st : St) (kk : Wd) (d : DC) (h : RelK W S kk st d) :
    (d.view x).cleanBit = decide (st.w kk % 2 = 1) := by
  obtain ⟨ok, m, _, _, hd⟩ := h
  rw [view_cleanBit x hd (pos_absOf W S st m _ (by omega))]
  simp only [absOf]; rw [trackBit_word]
  have : 0 < W := by have := ok.1; omega
  simp [this, Nat.testBit_zero]
theorem keepK (x : List Bool) (W S : ℕ) (st : St) (kk : Wd) (d : DC) (h : RelK W S kk st d) :
    RelK W S kk st (d.act (keepF (d.view x))) := by
  obtain ⟨ok, m, h1, h2, hd⟩ := h
  exact ⟨ok, m, h1, h2, keep_repr x _ _ (pos_absOf W S st m _ (by omega)) d hd⟩
def loopC (kk : Wd) (body : Code) : Code :=
  .loop (fun v => v.cleanBit) keepF (.seq (setKC 0) (.seq body (setKC (16 + kk.val))))
def compile : Prog → Code
  | .op o => opCode o
  | .seq p q => .seq (compile p) (compile q)
  | .ite k p q => .seq (setKC (16 + k.val))
      (brC (fun v => v.cleanBit) (.seq (setKC 0) (compile p)) (.seq (setKC 0) (compile q)))
  | .loop k p => .seq (setKC (16 + k.val)) (.seq (loopC k (compile p)) (setKC 0))
theorem compile_aux {x : List Bool} {W S : ℕ} {P : Prog} {st st' : St} {c : ℕ}
    (h : Run x W S P st st' c) :
    (∀ d, Rel W S st d → ∃ d' t, Exec x (compile P) d d' t ∧ Rel W S st' d' ∧ t ≤ c) ∧
    (∀ k p, P = .loop k p → ∀ d, RelK W S k st d →
      ∃ d' t, Exec x (loopC k (compile p)) d d' t ∧ RelK W S k st' d' ∧ t + 24 ≤ c) := by
  induction h with
  | op hv =>
    exact ⟨fun d hr => opCode_ok x W S _ _ hv d hr, fun k p e => by cases e⟩
  | seq _ _ ih1 ih2 =>
    refine ⟨fun d hr => ?_, fun k p e => by cases e⟩
    obtain ⟨d1, t1, e1, r1, c1⟩ := ih1.1 d hr
    obtain ⟨d2, t2, e2, r2, c2⟩ := ih2.1 d1 r1
    exact ⟨d2, t1 + t2, Exec.seq e1 e2, r2, by omega⟩
  | @iteT k p q st st' c hk _ ih =>
    refine ⟨fun d hr => ?_, fun k p e => by cases e⟩
    obtain ⟨d1, t1, e1, r1, c1⟩ := toK x W S st k d hr
    have ht := testK x W S st k d1 r1
    rw [hk] at ht
    obtain ⟨d2, t2, e2, r2, c2⟩ := fromK x W S st k _ (keepK x W S st k d1 r1)
    obtain ⟨d3, t3, e3, r3, c3⟩ := ih.1 d2 r2
    exact ⟨d3, t1 + (t2 + t3 + 1), Exec.seq e1 (Exec.brT (by simpa using ht) (Exec.seq e2 e3)), r3,
      by unfold ctlCost; omega⟩
  | @iteF k p q st st' c hk _ ih =>
    refine ⟨fun d hr => ?_, fun k p e => by cases e⟩
    obtain ⟨d1, t1, e1, r1, c1⟩ := toK x W S st k d hr
    have ht := testK x W S st k d1 r1
    rw [hk] at ht
    obtain ⟨d2, t2, e2, r2, c2⟩ := fromK x W S st k _ (keepK x W S st k d1 r1)
    obtain ⟨d3, t3, e3, r3, c3⟩ := ih.1 d2 r2
    exact ⟨d3, t1 + (t2 + t3 + 1), Exec.seq e1 (Exec.brF (by simpa using ht) (Exec.seq e2 e3)), r3,
      by unfold ctlCost; omega⟩
  | @loopF k p st hk =>
    have L : ∀ d, RelK W S k st d →
        ∃ d' t, Exec x (loopC k (compile p)) d d' t ∧ RelK W S k st d' ∧ t + 24 ≤ ctlCost := by
      intro d hd
      have ht := testK x W S st k d hd
      rw [hk] at ht
      exact ⟨_, 1, Exec.loopF (by simpa using ht), keepK x W S st k d hd, by unfold ctlCost; omega⟩
    refine ⟨fun d hr => ?_, fun k' p' e => by cases e; exact L⟩
    obtain ⟨d1, t1, e1, r1, c1⟩ := toK x W S st k d hr
    obtain ⟨d2, t2, e2, r2, c2⟩ := L d1 r1
    obtain ⟨d3, t3, e3, r3, c3⟩ := fromK x W S st k d2 r2
    exact ⟨d3, t1 + (t2 + t3), Exec.seq e1 (Exec.seq e2 e3), r3, by unfold ctlCost at c2 ⊢; omega⟩
  | @loopT k p st st₁ st₂ c c' hk _ _ ih1 ih2 =>
    have L : ∀ d, RelK W S k st d →
        ∃ d' t, Exec x (loopC k (compile p)) d d' t ∧ RelK W S k st₂ d' ∧ t + 24 ≤ c + c' + ctlCost := by
      intro d hd
      have ht := testK x W S st k d hd
      rw [hk] at ht
      obtain ⟨d2, t2, e2, r2, c2⟩ := fromK x W S st k _ (keepK x W S st k d hd)
      obtain ⟨d3, t3, e3, r3, c3⟩ := ih1.1 d2 r2
      obtain ⟨d4, t4, e4, r4, c4⟩ := toK x W S st₁ k d3 r3
      obtain ⟨d5, t5, e5, r5, c5⟩ := ih2.2 k p rfl d4 r4
      exact ⟨d5, (t2 + (t3 + t4)) + 1 + t5, Exec.loopT (by simpa using ht) (Exec.seq e2 (Exec.seq e3 e4)) e5,
        r5, by unfold ctlCost; omega⟩
    refine ⟨fun d hr => ?_, fun k' p' e => by cases e; exact L⟩
    obtain ⟨d1, t1, e1, r1, c1⟩ := toK x W S st k d hr
    obtain ⟨d2, t2, e2, r2, c2⟩ := L d1 r1
    obtain ⟨d3, t3, e3, r3, c3⟩ := fromK x W S st₂ k d2 r2
    exact ⟨d3, t1 + (t2 + t3), Exec.seq e1 (Exec.seq e2 e3), r3, by omega⟩
theorem compile_correct' {x : List Bool} {W S : ℕ} {P : Prog} {st st' : St} {c : ℕ}
    (h : Run x W S P st st' c) {d : DC} (hr : Rel W S st d) :
    ∃ d' t, Exec x (compile P) d d' t ∧ Rel W S st' d' ∧ t ≤ c :=
  (compile_aux h).1 d hr
end CS494.L1C
namespace CS494.L1C
theorem Rel.space_le' {W S : ℕ} {st : St} {d : DC} (h : Rel W S st d) :
    d.space ≤ peakBound W S + 2 * W + 10 + mBound W S := by
  obtain ⟨m, _, hm, hc⟩ := h.ca
  unfold DC.space
  rw [hc, h.ia, h.da]
  simp only [natBits_length, caCells_length]
  have := h.peak
  omega
end CS494.L1C
end

section
set_option autoImplicit false
namespace CS494.L1C
open CatalyticSorting494.Sorting
theorem addrL_replicate_false' (n : ℕ) : addrL (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]
theorem rightsF_spec (x : List Bool) (d₀ : DC) (B : ℕ) (hB : 1 ≤ B) :
    ∀ n h, Hoare x (reps n (caStep (some false) .right))
      (CAState d₀ ⟨List.replicate (h + 1) false, h⟩ B)
      (CAState d₀ ⟨List.replicate (h + n + 2) false, h + n + 1⟩ B) (n + 1) := by
  have one : ∀ h, Hoare x (caStep (some false) .right) (CAState d₀ ⟨List.replicate (h + 1) false, h⟩ B)
      (CAState d₀ ⟨List.replicate (h + 2) false, h + 1⟩ B) 1 := by
    intro h
    refine Hoare.act fun d hd => ?_
    have e : tupd ⟨List.replicate (h + 1) false, h⟩ (some false) .right = ⟨List.replicate (h + 2) false, h + 1⟩ := by
      rw [tupd_right_end _ _ _ (by simp)]
      simp only [Option.getD_some]
      congr 1
      rw [List.set_replicate_self, List.replicate_succ' (n := h + 1)]
    have := ca_act_state (x := x) hd (some false) .right (by rw [e, addrL_replicate_false']; omega)
    rwa [e] at this
  intro n
  induction n with
  | zero => intro h; exact one h
  | succ n ih =>
    intro h
    have := Hoare.seq (one h) (ih (h + 1))
    refine this.mono (fun _ h => h) (fun d hd => ?_) (by omega)
    have e1 : h + 1 + n + 2 = h + (n + 1) + 2 := by omega
    have e2 : h + 1 + n + 1 = h + (n + 1) + 1 := by omega
    rw [e1, e2] at hd; exact hd
def buildCA : Code :=
  .seq (reps 5 (caStep (some false) .right)) (.seq (caStep (some true) .right)
    (.seq (caStep (some false) .right) (reps 7 (caStep none .left))))
theorem caCells_001 : caCells 0 0 1 = List.replicate 6 false ++ [true, false, false] := by decide
theorem buildCA_spec (x : List Bool) (z : List Bool) (B : ℕ) (hB : 65 ≤ B) :
    Hoare x buildCA (fun d => d = DC.init z) (CAState (DC.init z) ⟨caCells 0 0 1, 0⟩ B) 16 := by
  have a1 : addrL (List.replicate 6 false ++ [true, false]) = 64 := by decide
  have a2 : addrL (List.replicate 6 false ++ [true, false, false]) = 64 := by decide
  have h0 : ∀ d, d = DC.init z → CAState (DC.init z) ⟨List.replicate (0 + 1) false, 0⟩ B d := by
    intro d hd; subst hd; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [DC.init]; omega⟩
  have h1 := rightsF_spec x (DC.init z) B (by omega) 5 0
  have h2 : Hoare x (caStep (some true) .right) (CAState (DC.init z) ⟨List.replicate (0 + 5 + 2) false, 0 + 5 + 1⟩ B)
      (CAState (DC.init z) ⟨List.replicate 6 false ++ [true, false], 7⟩ B) 1 := by
    refine Hoare.act fun d hd => ?_
    have e : tupd ⟨List.replicate (0 + 5 + 2) false, 0 + 5 + 1⟩ (some true) .right =
        ⟨List.replicate 6 false ++ [true, false], 7⟩ := by
      rw [tupd_right_end _ _ _ (by simp)]; rfl
    have := ca_act_state (x := x) hd (some true) .right (by rw [e]; dsimp only; rw [a1]; omega)
    rwa [e] at this
  have h3 : Hoare x (caStep (some false) .right) (CAState (DC.init z) ⟨List.replicate 6 false ++ [true, false], 7⟩ B)
      (CAState (DC.init z) ⟨List.replicate 6 false ++ [true, false, false], 8⟩ B) 1 := by
    refine Hoare.act fun d hd => ?_
    have e : tupd ⟨List.replicate 6 false ++ [true, false], 7⟩ (some false) .right =
        ⟨List.replicate 6 false ++ [true, false, false], 8⟩ := by
      rw [tupd_right_end _ _ _ (by simp)]; rfl
    have := ca_act_state (x := x) hd (some false) .right (by rw [e]; dsimp only; rw [a2]; omega)
    rwa [e] at this
  have h4 := lefts_spec x (DC.init z) (List.replicate 6 false ++ [true, false, false]) B 7 8
    (by rw [a2]; omega)
  refine (Hoare.seq h1 (Hoare.seq h2 (Hoare.seq h3 h4))).mono h0 (fun d hd => ?_) (by norm_num)
  rw [caCells_001]; exact hd
end CS494.L1C
end

section
set_option autoImplicit false
namespace CS494.L1C
open CatalyticSorting494.Sorting
theorem list_ext_getD {l₁ l₂ : List Bool} (hl : l₁.length = l₂.length)
    (h : ∀ i, l₁.getD i false = l₂.getD i false) : l₁ = l₂ := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this
theorem incM_logb (N j m : ℕ) (hj : j + 1 ≤ N) (hm : m ≤ Nat.log 2 N + 2) (hjm : j < 2 ^ m) :
    incM m j ≤ Nat.log 2 N + 2 := by
  by_cases h : incM m j = m
  · rw [h]; exact hm
  · have h1 := incM_eq m j h
    have h2 := (incM_le m j).2
    have : m ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
theorem mAt_logb (N m j : ℕ) (hm : m ≤ Nat.log 2 N + 2) (hm1 : 1 ≤ m) (hjm : j < 2 ^ m) :
    ∀ t, j + t ≤ N → mAt m j t ≤ Nat.log 2 N + 2 := by
  intro t
  induction t with
  | zero => intro _; exact hm
  | succ t ih =>
    intro ht
    exact incM_logb N (j + t) _ (by omega) (ih (by omega)) (mAt_spec m j hjm hm1 t).1
theorem reps_spec (x : List Bool) (c : Code) (P : ℕ → DC → Prop) (k : ℕ)
    (h : ∀ t, Hoare x c (P t) (P (t + 1)) k) : ∀ n, Hoare x (reps n c) (P 0) (P (n + 1)) ((n + 1) * k) := by
  have g : ∀ n s, Hoare x (reps n c) (P s) (P (s + n + 1)) ((n + 1) * k) := by
    intro n
    induction n with
    | zero => intro s; simp only [reps, Nat.add_zero, Nat.zero_add, Nat.one_mul]; exact h s
    | succ n ih =>
      intro s
      have := Hoare.seq (h s) (ih (s + 1))
      refine this.mono (fun _ h => h) (fun d hd => ?_) (le_of_eq (by ring))
      have e : s + 1 + n + 1 = s + (n + 1) + 1 := by omega
      rw [e] at hd; exact hd
  intro n; simpa using g n 0
theorem fwdId_spec (x : List Bool) (B W M : ℕ) (a₀ : Abs) (hFG : FG W M a₀) (hj : a₀.j = 0)
    (hM : ∀ j, j < W → ∀ m, m ≤ M → j < 2 ^ m → incM m j ≤ M) (hB : 256 * (W + 2) ≤ B)
    (hih : a₀.it.head = 0) (hdh : a₀.dt.head = 0) (hil : a₀.it.cells.length = W + 1)
    (hdl : a₀.dt.cells.length = W + 1) (hT2 : ∀ i, a₀.T 2 i = false) :
    Hoare x (fwdLoop [] none φz) (Repr B a₀)
      (fun d => ∃ m', 1 ≤ m' ∧ m' ≤ M ∧ W < 2 ^ m' ∧
        Repr B { a₀ with j := W, m := m', it := ⟨a₀.it.cells, W⟩, dt := ⟨a₀.dt.cells, W⟩ } d)
      (W * (4 * M + 99) + 1) := by
  have h := fwdLoop_spec x B W M [] none φz (by simp) (by simp) (by simp) hM hB a₀ hFG
  rw [hj, Nat.sub_zero] at h
  obtain ⟨hA, hAj⟩ := fwd_iter W M [] none φz (by simp) hM a₀ hFG W (by omega)
  have HF := fwd_closed [] none φz a₀ W (by simp) (by simp) hj hih hdh (by omega) (by omega) W le_rfl
  refine h.mono (fun _ h => h) (fun d hd => ⟨_, hA.m1, hA.mM, by have := hA.jm; rw [hAj, hj] at this; simpa using this, ?_⟩)
    (by simp)
  convert hd using 2
  · funext k i
    rw [HF.T]; simp only [fT]
    have hfC : ∀ t, fC [] φz a₀ t = false := fun t => by
      cases t with
      | zero => exact hT2 0
      | succ t => rfl
    split_ifs with h1 h2 h3 <;> simp_all
  · rw [hA.k0, hFG.k0]
  · rw [hAj, hj]; simp
  · exact (tape_eq (list_ext_getD HF.il (fun i => by rw [HF.ic]; split_ifs <;> rfl)) HF.ih).symm
  · exact (tape_eq (list_ext_getD HF.dl (fun i => by rw [HF.dc]; split_ifs <;> rfl)) HF.dh).symm
  · rw [HF.dy]
theorem reps_spec' (x : List Bool) (c : Code) (P : ℕ → DC → Prop) (k n : ℕ)
    (h : ∀ t, t ≤ n → Hoare x c (P t) (P (t + 1)) k) : Hoare x (reps n c) (P 0) (P (n + 1)) ((n + 1) * k) := by
  have g : ∀ m s, s + m ≤ n → Hoare x (reps m c) (P s) (P (s + m + 1)) ((m + 1) * k) := by
    intro m
    induction m with
    | zero => intro s hs; simp only [reps, Nat.add_zero, Nat.zero_add, Nat.one_mul]; exact h s (by omega)
    | succ m ih =>
      intro s hs
      have := Hoare.seq (h s (by omega)) (ih (s + 1) (by omega))
      refine this.mono (fun _ h => h) (fun d hd => ?_) (le_of_eq (by ring))
      have e : s + 1 + m + 1 = s + (m + 1) + 1 := by omega
      rw [e] at hd; exact hd
  simpa using g n 0 (by omega)
theorem abs_ext (a b : Abs) (hT : a.T = b.T) (hk : a.k = b.k) (hj : a.j = b.j) (hm : a.m = b.m)
    (hit : a.it = b.it) (hdt : a.dt = b.dt) (hdy : a.dirty = b.dirty) : a = b := by
  cases a; cases b; simp_all
def initT (W : ℕ) : ℕ → ℕ → Bool := fun k i =>
  if k = 0 then decide (i < W) else if k = 1 then decide (i = 0) else false
def extOne : Code := .seq (stepC (none, .right) (none, .right) (some true) none) incJC
def eS (W t mA vi vd : ℕ) (z : List Bool) : Abs :=
  { T := initT (W + t), k := 0, j := W + t, m := mAt mA W t, it := ⟨natBits (W + 1 + t) vi, W + t⟩,
    dt := ⟨natBits (W + 1 + t) vd, W + t⟩, dirty := z }
theorem natBits_mono_lt (W t v : ℕ) (hv : v < 2 ^ (W + 1)) : v < 2 ^ (W + 1 + t) :=
  lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega))
theorem tupd_ext (w v h : ℕ) (hv : v < 2 ^ w) (hh : h + 1 = w) :
    tupd ⟨natBits w v, h⟩ none .right = ⟨natBits (w + 1) v, h + 1⟩ := by
  rw [tupd_right_end _ _ _ (by simp; omega), set_getD_self' _ _ _ rfl, natBits_append_false _ _ hv]
theorem extOne_spec (x : List Bool) (B N W mA vi vd : ℕ) (z : List Bool) (t : ℕ) (hvi : vi < 2 ^ (W + 1))
    (hvd : vd < 2 ^ (W + 1)) (hmA1 : 1 ≤ mA) (hjm : W < 2 ^ mA) (hmN : mAt mA W t ≤ N)
    (hB : 256 * (W + t + 3) ≤ B) :
    Hoare x extOne (Repr B (eS W t mA vi vd z)) (Repr B (eS W (t + 1) mA vi vd z)) (4 * N + 21) := by
  have hs := mAt_spec mA W hjm hmA1 t
  have hp : Pos B (eS W t mA vi vd z) := ⟨by simp [eS], hs.1, by simp [eS]; omega⟩
  have h1 := step_spec x B _ hp (none, .right) (none, .right) (some true) none
  have hp1 : Pos B (absStep (eS W t mA vi vd z) (none, .right) (none, .right) (some true) none) :=
    ⟨hp.hk, hp.hj, hp.hB⟩
  have h2 := incJ_abs x B _ hp1 hs.2
  refine (Hoare.seq h1 h2).mono (fun _ h => h) (fun d hd => ?_) (by simp [absStep, eS]; omega)
  have e : ({ absStep (eS W t mA vi vd z) (none, .right) (none, .right) (some true) none with
      j := (absStep (eS W t mA vi vd z) (none, .right) (none, .right) (some true) none).j + 1,
      m := incM (absStep (eS W t mA vi vd z) (none, .right) (none, .right) (some true) none).m
        (absStep (eS W t mA vi vd z) (none, .right) (none, .right) (some true) none).j } : Abs) =
      eS W (t + 1) mA vi vd z := by
    apply abs_ext
    · funext k i; simp only [eS, absStep, setT, initT, Option.elim]
      by_cases hk : k = 0
      · subst hk; by_cases hi : i = W + t <;> simp [hi] <;> omega
      · simp [hk]
    · rfl
    · simp [eS, absStep]; omega
    · rfl
    · simp only [eS, absStep]; rw [tupd_ext _ _ _ (natBits_mono_lt W t vi hvi) (by omega)]
      congr 1 <;> omega
    · simp only [eS, absStep]; rw [tupd_ext _ _ _ (natBits_mono_lt W t vd hvd) (by omega)]
      congr 1 <;> omega
    · rfl
  rw [← e]; exact hd
def extC (C : ℕ) : Code := reps (C - 1) extOne
theorem extC_spec (x : List Bool) (B N W mA vi vd C : ℕ) (z : List Bool) (hC : 1 ≤ C)
    (hvi : vi < 2 ^ (W + 1)) (hvd : vd < 2 ^ (W + 1)) (hmA1 : 1 ≤ mA) (hjm : W < 2 ^ mA)
    (hmN : ∀ t, t ≤ C → mAt mA W t ≤ N) (hB : 256 * (W + C + 2) ≤ B) :
    Hoare x (extC C) (Repr B (eS W 0 mA vi vd z)) (Repr B (eS W C mA vi vd z)) (C * (4 * N + 21)) := by
  have := reps_spec' x extOne (fun t => Repr B (eS W t mA vi vd z)) (4 * N + 21) (C - 1)
    (fun t ht => extOne_spec x B N W mA vi vd z t hvi hvd hmA1 hjm (hmN t (by omega)) (by omega))
  rw [show C - 1 + 1 = C by omega] at this
  exact this
theorem bwdId_spec (x : List Bool) (B : ℕ) (a : Abs) (hk : a.k = 1) (hT1 : ∀ i, a.T 1 i = decide (i = 0))
    (hT2 : ∀ i, a.T 2 i = false) (hjm : a.j < 2 ^ a.m) (hB : 256 * (a.j + 2) ≤ B)
    (hih : a.it.head = a.j) (hdh : a.dt.head = a.j) (hil : a.j < a.it.cells.length)
    (hdl : a.j < a.dt.cells.length) :
    Hoare x (bwdLoop [] none trB) (Repr B a)
      (Repr B { a with j := 0, it := ⟨a.it.cells, 0⟩, dt := ⟨a.dt.cells, 0⟩ }) (a.j * (4 * a.m + 76) + 1) := by
  have h := bwdLoop_spec x B [] none trB (by simp) (by simp) (by simp) a ⟨hk, hjm, hT1⟩ hB
  have HB := bwd_closed [] none trB a a.j (by simp) (by simp) rfl hih hdh hil hdl a.j le_rfl
  refine h.mono (fun _ h => h) (fun d hd => ?_) (by simp)
  have e : (bwdCol [] none trB)^[a.j] a = { a with j := 0, it := ⟨a.it.cells, 0⟩, dt := ⟨a.dt.cells, 0⟩ } := by
    apply abs_ext
    · funext k i
      rw [HB.T]; simp only [bT, Nat.sub_self]
      rw [gC_tr]
      by_cases hk2 : k = 2
      · subst hk2; split_ifs <;> simp_all
      · simp only [hk2, if_false, reduceCtorEq, false_and]
    · rw [(bwd_iter [] none trB (by simp) a ⟨hk, hjm, hT1⟩ a.j).1.k1, hk]
    · rw [HB.j]; simp
    · rw [HB.m]
    · refine tape_eq (list_ext_getD HB.il (fun i => ?_)) (by rw [HB.ih]; simp)
      rw [HB.ic]; split_ifs with h1
      · simp only [gRes, trB, gIb]; rw [show a.j - (a.j - 1 - i) - 1 = i by omega]
      · rfl
    · refine tape_eq (list_ext_getD HB.dl (fun i => ?_)) (by rw [HB.dh]; simp)
      rw [HB.dc]; split_ifs with h1
      · simp only [gRes, trB, gDb]; rw [show a.j - (a.j - 1 - i) - 1 = i by omega]
      · rfl
    · rw [HB.dy]
  rw [← e]; exact hd
end CS494.L1C
end

section
set_option autoImplicit false
namespace CS494.L1C
open CatalyticSorting494.Sorting
def aJ (W v m : ℕ) (z : List Bool) : Abs :=
  { T := initT W, k := 0, j := 0, m := m, it := ⟨natBits (W + 1) v, 0⟩, dt := ⟨natBits (W + 1) 0, 0⟩,
    dirty := z }
def φinc : ColFn := fun _ ib db c => (false, xor ib c, db, ib && c)
def incIAc : Code := sweepOp kT [] none φinc [] none trB none id
theorem Hoare.ex {x : List Bool} {c : Code} {α : Type} {R : α → Prop} {P : α → DC → Prop} {Q : DC → Prop}
    {n : ℕ} (h : ∀ a, R a → Hoare x c (P a) Q n) : Hoare x c (fun d => ∃ a, R a ∧ P a d) Q n := by
  intro d ⟨a, ha, hd⟩; exact h a ha d hd
theorem fC_inc (W v m : ℕ) (z : List Bool) :
    ∀ i, i ≤ W → fC [] φinc (swA1 (aJ W v m z) true) i = cc v 0 true i := by
  intro i
  induction i with
  | zero => intro _; simp [fC, swA1, aJ, setT, cc]
  | succ i ih =>
    intro hi
    simp only [fC, φinc]
    rw [ih (by omega)]
    simp only [cc, maj, fIb, swA1, aJ]
    rw [natBits_getD]; simp [show i < W + 1 by omega]
theorem incIA_init_spec (x : List Bool) (z : List Bool) (B N W v : ℕ) (hv : v + 1 < 2 ^ W) (m : ℕ)
    (hm1 : 1 ≤ m) (hmN : m ≤ Nat.log 2 N + 2) (hWN : W ≤ N) (hB : 256 * (W + 2) ≤ B) :
    Hoare x incIAc (Repr B (aJ W v m z))
      (fun d => ∃ m', 1 ≤ m' ∧ m' ≤ Nat.log 2 N + 2 ∧ Repr B (aJ W (v + 1) m' z) d)
      (W * (8 * (Nat.log 2 N + 2) + 175) + 80) := by
  set M := Nat.log 2 N + 2
  have hM : ∀ j, j < W → ∀ m, m ≤ M → j < 2 ^ m → incM m j ≤ M :=
    fun j hj m hm hjm => incM_logb N j m (by omega) hm hjm
  have hsp := sweepOp_spec x B W M kT [] none φinc [] none trB none id (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) hM hB (aJ W v m z) rfl rfl hm1 hmN
    (fun i => by simp [aJ, initT]) (fun i => by simp [aJ, initT]) true (fun _ _ => rfl)
  have hC := swF_closed W [] none φinc none id (by simp) (by simp) (by simp) (aJ W v m z) true rfl rfl rfl
    (by simp [aJ]) (by simp [aJ]) (fun i => by simp [aJ, initT])
  have hFG : FG W M (swA1 (aJ W v m z) true) := by
    refine ⟨rfl, hm1, hmN, by simp [swA1, aJ], by simp [swA1, aJ], fun i => ?_⟩
    simp [swA1, setT, aJ, initT]
  obtain ⟨h1, _⟩ := fwd_iter W M [] none φinc (by simp) hM (swA1 (aJ W v m z) true) hFG W
    (by simp [swA1, aJ])
  have hv' : v < 2 ^ W := by omega
  have e : swF W [] none φinc [] none trB none id (aJ W v m z) true =
      aJ W (v + 1) (swF W [] none φinc [] none trB none id (aJ W v m z) true).m z := by
    apply abs_ext
    · funext k i; rw [hC.T]
      by_cases hk : k = 2
      · subst hk; simp [aJ, initT]
      · simp [hk, aJ]
    · exact hC.k
    · exact hC.j
    · rfl
    · refine tape_eq (natBits_ext (by rw [hC.il]; simp [aJ]) (fun i hi => ?_)) hC.ih
      rw [hC.ic]
      by_cases hiW : i < W
      · rw [if_pos hiW]
        simp only [fRes, φinc, List.map_nil]
        rw [fC_inc W v m z i (by omega)]
        simp only [fIb, swA1, aJ]; rw [natBits_getD]
        rw [show v + 1 = v + 0 + (true).toNat from rfl, add_testBit]; simp [hi]
      · rw [if_neg hiW]
        have : i = W := by omega
        subst this
        simp only [aJ]; rw [natBits_getD]
        simp [Nat.testBit_lt_two_pow hv', Nat.testBit_lt_two_pow hv]
    · refine tape_eq (list_ext_getD (by rw [hC.dl]; simp [aJ]) (fun i => ?_)) hC.dh
      rw [hC.dc]
      split_ifs <;> simp [fRes, φinc, fDb, swA1, aJ]
    · exact hC.dy
  refine hsp.mono (fun _ h => h) (fun d hd => ⟨(swF W [] none φinc [] none trB none id (aJ W v m z) true).m,
    by rw [hC.m]; exact h1.m1, by rw [hC.m]; exact h1.mM, ?_⟩) le_rfl
  rw [← e]; exact hd
theorem aJ_to_eS (W p m mA : ℕ) (z : List Bool) :
    ({ aJ W p m z with j := W, m := mA, it := ⟨(aJ W p m z).it.cells, W⟩, dt := ⟨(aJ W p m z).dt.cells, W⟩ } : Abs) = eS W 0 mA p 0 z := by
  apply abs_ext <;> simp [aJ, eS, mAt]
def iterC (C : ℕ) : Code :=
  .seq (fwdLoop [] none φz) (.seq (extC C) (.seq (setKC 1) (.seq (bwdLoop [] none trB) (.seq (setKC 0) incIAc))))
def iterCost (N C : ℕ) : ℕ :=
  N * (4 * (Nat.log 2 N + 2) + 99) + 1 + C * (4 * (Nat.log 2 N + 2) + 21) + 12 +
    (N * (4 * (Nat.log 2 N + 2) + 76) + 1) + 12 + (N * (8 * (Nat.log 2 N + 2) + 175) + 80)
theorem iter_spec (x : List Bool) (z : List Bool) (B N C p : ℕ) (hC : 4 ≤ C) (hpN : C * (p + 1) ≤ N)
    (hB : 256 * (N + 2) ≤ B) (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ Nat.log 2 N + 2) :
    Hoare x (iterC C) (Repr B (aJ (C * p) p m z))
      (fun d => ∃ m', 1 ≤ m' ∧ m' ≤ Nat.log 2 N + 2 ∧ Repr B (aJ (C * (p + 1)) (p + 1) m' z) d)
      (iterCost N C) := by
  set M := Nat.log 2 N + 2 with hMdef
  set W := C * p with hW
  have hWC : C * (p + 1) = W + C := by rw [hW]; ring
  have hp1 : p + 1 < 2 ^ (W + C) := by
    rw [← hWC]
    calc p + 1 < 2 ^ (p + 1) := Nat.lt_two_pow_self
      _ ≤ 2 ^ (C * (p + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hpW1 : p < 2 ^ (W + 1) := by
    calc p < 2 ^ p := Nat.lt_two_pow_self
      _ ≤ 2 ^ (W + 1) := Nat.pow_le_pow_right (by norm_num) (by rw [hW]; nlinarith)
  have hM : ∀ j, j < W → ∀ m, m ≤ M → j < 2 ^ m → incM m j ≤ M :=
    fun j hj m hm hjm => incM_logb N j m (by omega) hm hjm
  have hFG : FG W M (aJ W p m z) := ⟨rfl, hm1, hmN, by simp [aJ], by simp [aJ], fun i => by simp [aJ, initT]⟩
  have hF := fwdId_spec x B W M (aJ W p m z) hFG rfl hM (by omega) rfl rfl (by simp [aJ]) (by simp [aJ])
    (fun i => by simp [aJ, initT])
  have hrest : ∀ mA, (1 ≤ mA ∧ mA ≤ M ∧ W < 2 ^ mA) →
      Hoare x (.seq (extC C) (.seq (setKC 1) (.seq (bwdLoop [] none trB) (.seq (setKC 0) incIAc))))
        (Repr B (eS W 0 mA p 0 z))
        (fun d => ∃ m', 1 ≤ m' ∧ m' ≤ M ∧ Repr B (aJ (C * (p + 1)) (p + 1) m' z) d)
        (C * (4 * M + 21) + 12 + (N * (4 * M + 76) + 1) + 12 + (N * (8 * M + 175) + 80)) := by
    rintro mA ⟨hA1, hAM, hAj⟩
    have hmt : ∀ t, t ≤ C → mAt mA W t ≤ M := fun t ht => mAt_logb N mA W hAM hA1 hAj t (by omega)
    have h1 := extC_spec x B M W mA p 0 C z (by omega) hpW1 (by positivity) hA1 hAj hmt (by omega)
    have hsC := mAt_spec mA W hAj hA1 C
    have hpE : Pos B (eS W C mA p 0 z) := ⟨by simp [eS], hsC.1, by simp [eS]; omega⟩
    have h2 := setK_abs x B _ hpE 1
    have h3 := bwdId_spec x B { eS W C mA p 0 z with k := 1 } rfl (fun i => by simp [eS, initT])
      (fun i => by simp [eS, initT]) hsC.1 (by simp [eS]; omega) rfl rfl (by simp [eS])
      (by simp [eS])
    have e2 : ∀ d, Repr B { ({ eS W C mA p 0 z with k := 1 } : Abs) with j := 0, it := ⟨({ eS W C mA p 0 z with k := 1 } : Abs).it.cells, 0⟩, dt := ⟨({ eS W C mA p 0 z with k := 1 } : Abs).dt.cells, 0⟩ } d →
        Repr B { aJ (W + C) p (mAt mA W C) z with k := 1 } d := by
      intro d hd
      have e : ({ ({ eS W C mA p 0 z with k := 1 } : Abs) with j := 0, it := ⟨({ eS W C mA p 0 z with k := 1 } : Abs).it.cells, 0⟩, dt := ⟨({ eS W C mA p 0 z with k := 1 } : Abs).dt.cells, 0⟩ } : Abs) = { aJ (W + C) p (mAt mA W C) z with k := 1 } := by
        apply abs_ext <;> simp [eS, aJ]
        · congr 1; omega
        · congr 1; omega
      rw [← e]; exact hd
    have h3' := h3.mono (fun _ h => h) e2 le_rfl
    have hpE' : Pos B { aJ (W + C) p (mAt mA W C) z with k := 1 } := ⟨by simp, by simp [aJ], by simp [aJ]; omega⟩
    have h4 := setK_abs x B _ hpE' 0
    have e1 : ({ ({ aJ (W + C) p (mAt mA W C) z with k := 1 } : Abs) with k := 0 } : Abs) = aJ (W + C) p (mAt mA W C) z := by
      apply abs_ext <;> simp [aJ]
    rw [e1] at h4
    have h5 := incIA_init_spec x z B N (W + C) p hp1 (mAt mA W C) hsC.2 (hmt C le_rfl) (by omega) (by omega)
    have := Hoare.seq h1 (Hoare.seq h2 (Hoare.seq h3' (Hoare.seq h4 h5)))
    refine this.mono (fun _ h => h) (fun d hd => ?_) ?_
    · rw [hWC]; exact hd
    · have q1 : ({ eS W C mA p 0 z with k := 1 } : Abs).j * (4 * ({ eS W C mA p 0 z with k := 1 } : Abs).m + 76)
          ≤ N * (4 * M + 76) := Nat.mul_le_mul (by simp [eS]; omega) (by simp [eS]; have := hmt C le_rfl; omega)
      have q2 : (W + C) * (8 * M + 175) ≤ N * (8 * M + 175) := Nat.mul_le_mul_right _ (by omega)
      dsimp only at q1 ⊢
      simp only [← hMdef] at *
      omega
  have hF' : Hoare x (fwdLoop [] none φz) (Repr B (aJ W p m z))
      (fun d => ∃ mA, (1 ≤ mA ∧ mA ≤ M ∧ W < 2 ^ mA) ∧ Repr B (eS W 0 mA p 0 z) d) (W * (4 * M + 99) + 1) :=
    hF.mono (fun _ h => h) (fun d ⟨mA, h1, h2, h3, hd⟩ => ⟨mA, ⟨h1, h2, h3⟩, by rw [← aJ_to_eS]; exact hd⟩) le_rfl
  have := Hoare.seq hF' (Hoare.ex hrest)
  refine this.mono (fun _ h => h) (fun _ h => h) ?_
  unfold iterCost
  have q : W * (4 * M + 99) ≤ N * (4 * M + 99) := Nat.mul_le_mul_right _ (by omega)
  simp only [← hMdef]; omega
end CS494.L1C
end

section
set_option autoImplicit false
namespace CS494.L1C
open CatalyticSorting494.Sorting
def initCode' (C : ℕ) : Code :=
  .seq (.seq buildCA (.seq (setKC 1) (.seq (stepC nS nS (some true) none) (setKC 0))))
    (.loop (fun v => v.inputBit) keepF (iterC C))
def aS (z : List Bool) : Abs :=
  { T := fun _ _ => false, k := 0, j := 0, m := 1, it := IndexTape.initial, dt := IndexTape.initial, dirty := z }
theorem start_spec (x z : List Bool) (B : ℕ) (hB : 512 ≤ B) :
    Hoare x (.seq buildCA (.seq (setKC 1) (.seq (stepC nS nS (some true) none) (setKC 0))))
      (fun d => d = DC.init z) (Repr B (aJ 0 0 1 z)) 41 := by
  have h1 := buildCA_spec x z B (by omega)
  have h1' : Hoare x buildCA (fun d => d = DC.init z) (Repr B (aS z)) 16 := by
    refine h1.mono (fun _ h => h) (fun d hd => ⟨by rw [hd.ii]; rfl, hd.ci, by rw [hd.di]; rfl, ?_, hd.dy, hd.pk⟩) le_rfl
    rw [hd.cl]; funext a; simp [DC.init, aS, cleanOf]
  have hp : Pos B (aS z) := ⟨by simp [aS], by simp [aS], by simp [aS]; omega⟩
  have h2 := setK_abs x B (aS z) hp 1
  have hp2 : Pos B { aS z with k := 1 } := ⟨by simp, hp.hj, hp.hB⟩
  have h3 := step_spec x B _ hp2 nS nS (some true) none
  have hp3 : Pos B (absStep { aS z with k := 1 } nS nS (some true) none) := ⟨by simp [absStep], hp.hj, hp.hB⟩
  have h4 := setK_abs x B _ hp3 0
  have e : ({ absStep { aS z with k := 1 } nS nS (some true) none with k := 0 } : Abs) = aJ 0 0 1 z := by
    apply abs_ext
    · funext k i; simp only [absStep, aS, aJ, setT, initT, Option.elim]
      by_cases hk : k = 0
      · simp [hk]
      · by_cases hk1 : k = 1 <;> simp [hk, hk1]
    · rfl
    · rfl
    · rfl
    · simp [absStep, aS, aJ, IndexTape.initial]; decide
    · simp [absStep, aS, aJ, IndexTape.initial]; decide
    · rfl
  rw [e] at h4
  exact (Hoare.seq h1' (Hoare.seq h2 (Hoare.seq h3 h4))).mono (fun _ h => h) (fun _ h => h) (by omega)
theorem aJ_address (W v m : ℕ) (z : List Bool) (hv : v < 2 ^ (W + 1)) : (aJ W v m z).it.address = v := by
  rw [address_eq]; simp only [aJ]; rw [addrL_natBits, Nat.mod_eq_of_lt hv]
theorem init_correct' (C L S : ℕ) (hC : 4 ≤ C) (hL : 1 ≤ L) (x z : List Bool)
    (hx : ∀ p, p ≤ L → x.getD p false = decide (p < L)) (hLW : L < 2 ^ (C * L)) :
    ∃ d t, Exec x (initCode' C) (DC.init z) d t ∧ Rel (C * L) S (St.init L z) d ∧
      t ≤ 10000 * (C * L + 2) ^ 3 := by
  set N := C * L with hN
  set B := peakBound N S
  set M := Nat.log 2 N + 2 with hMdef
  have hPB := peak_ge N S
  have hst := start_spec x z B (by omega)
  have hpos : ∀ p m, p ≤ L → Pos B (aJ (C * p) p m z) := fun p m hp =>
    ⟨by simp [aJ], by simp [aJ], by simp [aJ]; omega⟩
  have hvlt : ∀ p, p ≤ L → p < 2 ^ (C * p + 1) := fun p hp =>
    calc p < 2 ^ p := Nat.lt_two_pow_self
      _ ≤ 2 ^ (C * p + 1) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hview : ∀ p m d, p ≤ L → Repr B (aJ (C * p) p m z) d → (d.view x).inputBit = decide (p < L) := by
    intro p m d hp hd
    rw [view_inputBit x hd, aJ_address _ _ _ _ (hvlt p hp), hx p hp]
  have hloop := Hoare.loop (x := x) (t := fun v => v.inputBit) (f := keepF) (p := iterC C)
    (fun i d => i ≤ L ∧ ∃ m, (1 ≤ m ∧ m ≤ M) ∧ Repr B (aJ (C * (L - i)) (L - i) m z) d)
    (fun d => ∃ m, (1 ≤ m ∧ m ≤ M) ∧ Repr B (aJ (C * L) L m z) d) (iterCost N C)
    (fun d ⟨_, m, hm, hd⟩ => by
      simp only [Nat.sub_zero] at hd
      refine ⟨by rw [hview L m d le_rfl hd]; simp, m, hm, keep_repr x B _ (hpos L m le_rfl) d hd⟩)
    (fun i => by
      intro d' ⟨d, ⟨hi, m, hm, hd⟩, hd'⟩
      subst hd'
      have hk := keep_repr x B _ (hpos _ m (by omega)) d hd
      have := iter_spec x z B N C (L - (i + 1)) hC (by rw [hN]; exact Nat.mul_le_mul_left _ (by omega))
        (by omega) m hm.1 hm.2 _ hk
      obtain ⟨d₂, t, e, ⟨m', h1, h2, q⟩, l⟩ := this
      refine ⟨d₂, t, e, ⟨by omega, m', ⟨h1, h2⟩, ?_⟩, l⟩
      rw [show L - (i + 1) + 1 = L - i by omega] at q; exact q)
    (fun i d ⟨hi, m, hm, hd⟩ => by rw [hview _ m d (by omega) hd]; simp; omega) L
  obtain ⟨d1, t1, e1, r1, c1⟩ := hst (DC.init z) rfl
  have r1' : L ≤ L ∧ ∃ m, (1 ≤ m ∧ m ≤ M) ∧ Repr B (aJ (C * (L - L)) (L - L) m z) d1 :=
    ⟨le_rfl, 1, ⟨le_rfl, by omega⟩, by simpa using r1⟩
  obtain ⟨d2, t2, e2, ⟨m, hm, r2⟩, c2⟩ := hloop d1 r1'
  refine ⟨d2, t1 + t2, ?_, ?_, ?_⟩
  · exact Exec.seq e1 e2
  · have hMb : M ≤ mBound N S := by
      unfold mBound; have := Nat.log_mono_right (b := 2) (show N ≤ N + S + 2 by omega); omega
    have e : aJ N L m z = absOf N (St.init L z) m := by
      apply abs_ext
      · funext k i; simp only [aJ, absOf, initT, trackBit, St.init]
        split_ifs <;> simp_all
      all_goals simp [aJ, absOf, St.init]
    rw [e] at r2
    exact repr_rel (by nlinarith) (fun i => by simp [St.init]) (by simpa [St.init] using hLW)
      (by simp [St.init]) (by simp [St.init]) (by simp [St.init]) hm.1 (le_trans hm.2 hMb) r2
  · have hlg : Nat.log 2 N ≤ N := Nat.log_le_self 2 N
    have hCN : C ≤ N := by rw [hN]; nlinarith
    have hLN : L ≤ N := by rw [hN]; nlinarith
    have hit : iterCost N C ≤ 20 * N * N + 411 * N + 106 := by
      unfold iterCost
      nlinarith
    have : L * (iterCost N C + 1) ≤ N * (20 * N * N + 411 * N + 107) :=
      Nat.mul_le_mul hLN (by omega)
    nlinarith
end CS494.L1C
end

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
def compile : Prog → Code := L1C.compile
def initCode (C : ℕ) : Code := L1C.initCode' C
def initCost (C L : ℕ) : ℕ := 10000 * (C * L + 2) ^ 3
theorem compile_correct {x : List Bool} {W S : ℕ} {P : Prog} {st st' : St} {c : ℕ}
    (h : Run x W S P st st' c) {d : DC} (hr : Rel W S st d) :
    ∃ d' t, Exec x (compile P) d d' t ∧ Rel W S st' d' ∧ t ≤ c :=
  L1C.compile_correct' h hr
theorem init_correct (C L S : ℕ) (hC : 4 ≤ C) (hL : 1 ≤ L) (x z : List Bool)
    (hx : ∀ p, p ≤ L → x.getD p false = decide (p < L)) (hLW : L < 2 ^ (C * L)) :
    ∃ d t, Exec x (initCode C) (DC.init z) d t ∧ Rel (C * L) S (St.init L z) d ∧
      t ≤ initCost C L :=
  L1C.init_correct' C L S hC hL x z hx hLW
theorem Rel.space_le {W S : ℕ} {st : St} {d : DC} (h : Rel W S st d) :
    d.space ≤ peakBound W S + 2 * W + 10 + mBound W S :=
  L1C.Rel.space_le' h
end CS494
end


