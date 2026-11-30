-- Prove2me | Definitions.hex_b8.hex_be.Def_CS494_T11U2
-- name    : CS494_T11U2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:08:52.334319+00:00
-- url     : https://prove2.me/theorems/b8be7449-ea44-4416-95d5-e84de9e3d2a3
-- title:
--   Catalytic circuit evaluation library, unit 2 (step programs)
-- statement:
--   Library unit for the machine-level formalization of Theorem 1.1 (catalytic evaluation of symmetric circuits): structured machine code and its compiler to the catalytic machine model, a word machine (L1) with Hoare-style specifications and macros, the abstract Cook-trick recursion over registers, and the register/encoding layouts used by the evaluator. It contains definitions together with the lemmas about them that later units use.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.1, proof of Theorem 1.1

import Definitions.hex_d2.hex_8c.Def_CS494_T11U1

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
def WP (x : List Bool) (W S : ℕ) (P : Prog) (st : St) (Q : St → ℕ → Prop) : Prop :=
  ∃ st' c, Run x W S P st st' c ∧ Q st' c
namespace WP
variable {x : List Bool} {W S : ℕ}
theorem mono {P : Prog} {st : St} {Q Q' : St → ℕ → Prop} (h : WP x W S P st Q)
    (hQ : ∀ s c, Q s c → Q' s c) : WP x W S P st Q' := by
  obtain ⟨s, c, hr, hq⟩ := h; exact ⟨s, c, hr, hQ s c hq⟩
theorem seq {P Q : Prog} {st : St} {R : St → ℕ → Prop}
    (h : WP x W S P st (fun s1 c1 => WP x W S Q s1 (fun s2 c2 => R s2 (c1 + c2)))) :
    WP x W S (.seq P Q) st R := by
  obtain ⟨s1, c1, hr1, s2, c2, hr2, hR⟩ := h
  exact ⟨s2, c1 + c2, Run.seq hr1 hr2, hR⟩
theorem op {o : Op} {st : St} {Q : St → ℕ → Prop} (hv : o.Valid S st)
    (hq : Q (o.apply x W st) (opCost W S)) : WP x W S (.op o) st Q :=
  ⟨_, _, Run.op hv, hq⟩
theorem iteT {k : Wd} {P Q : Prog} {st : St} {R : St → ℕ → Prop} (hb : st.w k % 2 = 1)
    (h : WP x W S P st (fun s c => R s (c + ctlCost))) : WP x W S (.ite k P Q) st R := by
  obtain ⟨s, c, hr, hR⟩ := h; exact ⟨s, _, Run.iteT hb hr, hR⟩
theorem iteF {k : Wd} {P Q : Prog} {st : St} {R : St → ℕ → Prop} (hb : st.w k % 2 = 0)
    (h : WP x W S Q st (fun s c => R s (c + ctlCost))) : WP x W S (.ite k P Q) st R := by
  obtain ⟨s, c, hr, hR⟩ := h; exact ⟨s, _, Run.iteF hb hr, hR⟩
theorem ofSpec {P : Prog} {pre : St → Prop} {post : St → St → Prop} {cost : St → ℕ}
    {st : St} {Q : St → ℕ → Prop} (h : Spec x W S P pre post cost) (hp : pre st)
    (hq : ∀ s c, Run x W S P st s c → post st s → c ≤ cost st → Q s c) : WP x W S P st Q := by
  obtain ⟨s, c, hr, hpo, hc⟩ := h st hp
  exact ⟨s, c, hr, hq s c hr hpo hc⟩
theorem loop {k : Wd} {P : Prog} (Inv : St → Prop) (Φ : St → ℕ)
    (hbody : ∀ st, Inv st → st.w k % 2 = 1 →
      WP x W S P st (fun s c => Inv s ∧ c + ctlCost + Φ s ≤ Φ st))
    {st : St} (h0 : Inv st) :
    WP x W S (.loop k P) st (fun s c => Inv s ∧ s.w k % 2 = 0 ∧ c ≤ Φ st + ctlCost) := by
  suffices H : ∀ n, ∀ st, Inv st → Φ st ≤ n →
      WP x W S (.loop k P) st (fun s c => Inv s ∧ s.w k % 2 = 0 ∧ c ≤ Φ st + ctlCost) from
    H _ st h0 le_rfl
  intro n
  induction n with
  | zero =>
    intro st hi hΦ
    rcases Nat.mod_two_eq_zero_or_one (st.w k) with hb | hb
    · exact ⟨st, ctlCost, Run.loopF hb, hi, hb, by omega⟩
    · obtain ⟨s1, c1, _, _, hc⟩ := hbody st hi hb
      simp [ctlCost] at hc; omega
  | succ n ih =>
    intro st hi hΦ
    rcases Nat.mod_two_eq_zero_or_one (st.w k) with hb | hb
    · exact ⟨st, ctlCost, Run.loopF hb, hi, hb, by omega⟩
    · obtain ⟨s1, c1, hr1, hi1, hc1⟩ := hbody st hi hb
      have hct : 0 < ctlCost := by simp [ctlCost]
      obtain ⟨s2, c2, hr2, hi2, hb2, hc2⟩ := ih s1 hi1 (by omega)
      exact ⟨s2, c1 + c2 + ctlCost, Run.loopT hb hr1 hr2, hi2, hb2, by omega⟩
end WP
structure Bnd (W : ℕ) (st : St) : Prop where
  w : ∀ i, st.w i < 2 ^ W
  ia : st.ia < 2 ^ W
  da : st.da < 2 ^ W
  stk : ∀ f ∈ st.stk, f < 16
theorem lt_two_pow_of_or {W a b : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) : a ||| b < 2 ^ W :=
  Nat.or_lt_two_pow ha hb
theorem Bnd.set {W : ℕ} {st : St} (h : Bnd W st) (d : Wd) (v : ℕ) (hv : v < 2 ^ W) :
    Bnd W (st.set d v) := by
  refine ⟨fun i => ?_, h.ia, h.da, h.stk⟩
  simp only [St.set, Function.update_apply]
  split_ifs
  · exact hv
  · exact h.w i
theorem Bnd.apply {x : List Bool} {W S : ℕ} (hW : 16 ≤ 2 ^ W) {st : St} (h : Bnd W st) (o : Op)
    (hv : o.Valid S st) : Bnd W (o.apply x W st) := by
  have hpos : 0 < 2 ^ W := by positivity
  have h1 : 1 < 2 ^ W := by omega
  cases o with
  | zero d => exact h.set d 0 hpos
  | inc d => exact h.set _ _ (Nat.mod_lt _ hpos)
  | dec d => exact h.set _ _ (Nat.mod_lt _ hpos)
  | add d a b => exact h.set _ _ (Nat.mod_lt _ hpos)
  | sub d a b => exact h.set _ _ (Nat.mod_lt _ hpos)
  | copy d a => exact h.set _ _ (h.w a)
  | shl d a => exact h.set _ _ (Nat.mod_lt _ hpos)
  | shr d a => exact h.set _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (h.w a))
  | band d a b => exact h.set _ _ (lt_of_le_of_lt Nat.and_le_left (h.w a))
  | bor d a b => exact h.set _ _ (Nat.or_lt_two_pow (h.w a) (h.w b))
  | bxor d a b => exact h.set _ _ (Nat.xor_lt_two_pow (h.w a) (h.w b))
  | lt d a b => exact h.set _ _ (by split_ifs <;> omega)
  | eqz d a => exact h.set _ _ (by split_ifs <;> omega)
  | nez d a => exact h.set _ _ (by split_ifs <;> omega)
  | setIA a => exact ⟨h.w, h.w a, h.da, h.stk⟩
  | getIA d => exact h.set _ _ h.ia
  | incIA => exact ⟨h.w, Nat.mod_lt _ hpos, h.da, h.stk⟩
  | setDA a => exact ⟨h.w, h.ia, h.w a, h.stk⟩
  | getDA d => exact h.set _ _ h.da
  | incDA => exact ⟨h.w, h.ia, Nat.mod_lt _ hpos, h.stk⟩
  | readIn d => exact h.set _ _ (by split_ifs <;> omega)
  | readD d => exact h.set _ _ (by split_ifs <;> omega)
  | writeD a => exact ⟨h.w, h.ia, h.da, h.stk⟩
  | push c =>
    refine ⟨h.w, h.ia, h.da, fun f hf => ?_⟩
    simp only [Op.apply, List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | hf
    · exact h.stk f hf
    · subst hf; exact hv.1
  | pop d =>
    have hb : st.stk.getLastD 0 < 2 ^ W := by
      rcases List.eq_nil_or_concat st.stk with he | ⟨L, b, hb⟩
      · rw [he]; simp [hpos]
      · have := h.stk b (by rw [hb]; simp)
        rw [hb]; simp; omega
    refine ⟨(h.set d _ hb).w, h.ia, h.da, fun f hf => ?_⟩
    exact h.stk f (List.mem_of_mem_dropLast hf)
theorem Bnd.run {x : List Bool} {W S : ℕ} (hW : 16 ≤ 2 ^ W) {P : Prog} {st st' : St} {c : ℕ}
    (hr : Run x W S P st st' c) (h : Bnd W st) : Bnd W st' := by
  induction hr with
  | op hv => exact h.apply hW _ hv
  | seq _ _ ih1 ih2 => exact ih2 (ih1 h)
  | iteT _ _ ih => exact ih h
  | iteF _ _ ih => exact ih h
  | loopF _ => exact h
  | loopT _ _ _ ih1 ih2 => exact ih2 (ih1 h)
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace CS494
open CatalyticSorting494.Sorting
theorem s5_regVal_zero (D : List Bool) (a : ℕ) : regVal D a 0 = 0 := by simp [regVal]
theorem s5_regVal_succ (D : List Bool) (a K : ℕ) :
    regVal D a (K + 1) = regVal D a K + (D.getD (a + K) false).toNat * 2 ^ K := by
  simp [regVal, List.range_succ]
theorem s5_regVal_lt (D : List Bool) (a K : ℕ) : regVal D a K < 2 ^ K := by
  induction K with
  | zero => simp [s5_regVal_zero]
  | succ K ih =>
    rw [s5_regVal_succ, pow_succ]
    have : (D.getD (a + K) false).toNat ≤ 1 := Bool.toNat_le _
    nlinarith
theorem s5_regVal_testBit (D : List Bool) (a K t : ℕ) :
    (regVal D a K).testBit t = (decide (t < K) && D.getD (a + t) false) := by
  induction K with
  | zero => simp [s5_regVal_zero]
  | succ K ih =>
    rw [s5_regVal_succ, mul_comm, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (s5_regVal_lt D a K)]
    split_ifs with h
    · rw [ih]; simp [h, show t < K + 1 by omega]
    · rcases Nat.lt_or_ge t (K + 1) with h2 | h2
      · have : t = K := by omega
        subst this
        cases D.getD (a + t) false <;> simp
      · have h3 : t - K ≠ 0 := by omega
        cases hb : D.getD (a + K) false <;> simp [Nat.testBit_eq_decide_div_mod_eq] <;>
          (try omega) <;> simp [Nat.div_eq_of_lt (Nat.one_lt_two_pow h3)] <;> omega
theorem s5_regVal_eq_iff (D : List Bool) (a K n : ℕ) :
    regVal D a K = n ↔ n < 2 ^ K ∧ ∀ t < K, n.testBit t = D.getD (a + t) false := by
  constructor
  · rintro rfl
    refine ⟨s5_regVal_lt D a K, fun t ht => ?_⟩
    simp [s5_regVal_testBit, ht]
  · rintro ⟨hn, h⟩
    apply Nat.eq_of_testBit_eq
    intro t
    rw [s5_regVal_testBit]
    rcases Nat.lt_or_ge t K with ht | ht
    · simp [ht, h t ht]
    · simp [show ¬ t < K by omega, Nat.testBit_lt_two_pow (lt_of_lt_of_le hn
        (Nat.pow_le_pow_right (by norm_num) ht))]
theorem s5_writeReg_length (D : List Bool) (a K v : ℕ) : (writeReg D a K v).length = D.length := by
  simp [writeReg]
theorem s5_writeReg_getD (D : List Bool) (a K v p : ℕ) :
    (writeReg D a K v).getD p false =
      if p < D.length then (if a ≤ p ∧ p < a + K then v.testBit (p - a) else D.getD p false)
      else false := by
  simp only [writeReg, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  by_cases h1 : p < D.length
  · rw [if_pos h1, List.getElem?_eq_getElem h1]
    by_cases h2 : a ≤ p ∧ p < a + K <;> simp [h2]
  · rw [if_neg h1, List.getElem?_eq_none (by omega)]
    simp
theorem s5_writeReg_getD_outside (D : List Bool) (a K v p : ℕ) (h : p < a ∨ a + K ≤ p) :
    (writeReg D a K v).getD p false = D.getD p false := by
  rw [s5_writeReg_getD]
  split_ifs with h1 h2
  · omega
  · rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : D.length ≤ p)]
theorem s5_regVal_writeReg_same (D : List Bool) (a K v : ℕ) (h : a + K ≤ D.length) :
    regVal (writeReg D a K v) a K = v % 2 ^ K := by
  rw [s5_regVal_eq_iff]
  refine ⟨Nat.mod_lt _ (by positivity), fun t ht => ?_⟩
  rw [s5_writeReg_getD, if_pos (by omega), if_pos (by omega), Nat.testBit_mod_two_pow]
  simp [ht]
theorem s5_regVal_writeReg_disjoint (D : List Bool) (a K v b K' : ℕ)
    (h : b + K' ≤ a ∨ a + K ≤ b) :
    regVal (writeReg D a K v) b K' = regVal D b K' := by
  rw [s5_regVal_eq_iff]
  refine ⟨s5_regVal_lt _ _ _, fun t ht => ?_⟩
  rw [s5_writeReg_getD_outside _ _ _ _ _ (by omega), s5_regVal_testBit]
  simp [ht]
theorem s5_cast_addS (K a v : ℕ) (pos : Bool) :
    (((if pos then (a + v) % 2 ^ K else (a + (2 ^ K - v % 2 ^ K)) % 2 ^ K) : ℕ) : ZMod (2 ^ K)) =
      (a : ZMod (2 ^ K)) + (if pos then 1 else -1) * (v : ZMod (2 ^ K)) := by
  cases pos
  · simp only [Bool.false_eq_true, if_false, ZMod.natCast_mod]
    have h1 : v % 2 ^ K ≤ 2 ^ K := (Nat.mod_lt _ (by positivity)).le
    have h0 : ((2 : ZMod (2 ^ K))) ^ K = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ K)
    push_cast [Nat.cast_sub h1]
    rw [h0, ZMod.natCast_mod]
    ring
  · simp only [if_true, ZMod.natCast_mod]
    push_cast; ring
open Classical in
theorem decode_writeReg (C : SymCircuit) (hC : C.WellFormed) (D : List Bool)
    (hlen : D.length = capacity C.wireCount C.depth) (r : RName) (hr : InLayout C r) (u : ℕ) :
    decode C (writeReg D (regAddr C r) C.fieldWidth u) =
      Function.update (decode C D) r (u : ZMod (NC C)) := by
  funext r'
  have hb := regAddr_bound C hC r hr
  by_cases hrr : r' = r
  · subst hrr
    simp only [decode, if_pos hr, Function.update_self]
    rw [s5_regVal_writeReg_same _ _ _ _ (by rw [hlen]; exact hb), ZMod.natCast_mod]
  · rw [Function.update_of_ne hrr]
    simp only [decode]
    split_ifs with hr'
    · rw [s5_regVal_writeReg_disjoint]
      rcases regAddr_disjoint C hC r r' hr hr' (Ne.symm hrr) with h | h
      · right; exact h
      · left; exact h
    · rfl
theorem regFrame_writeReg (C : SymCircuit) (D : List Bool) (r : RName) (hr : InLayout C r)
    (u : ℕ) : RegFrame C D (writeReg D (regAddr C r) C.fieldWidth u) := by
  refine ⟨s5_writeReg_length _ _ _ _, fun p hp => ?_⟩
  apply s5_writeReg_getD_outside
  have := hp r hr
  omega
open Classical in
noncomputable def addAll {N : ℕ} (L : List (RName × ZMod N)) (ρ : Regs N) : Regs N := fun r =>
  ρ r + (L.map (fun p => if p.1 = r then p.2 else 0)).sum
theorem addAll_nil {N : ℕ} (ρ : Regs N) : addAll [] ρ = ρ := by
  funext r; simp [addAll]
open Classical in
theorem addAll_snoc {N : ℕ} (L : List (RName × ZMod N)) (r : RName) (c : ZMod N) (ρ : Regs N) :
    addAll (L ++ [(r, c)]) ρ = Function.update (addAll L ρ) r (addAll L ρ r + c) := by
  funext r'
  by_cases h : r' = r
  · subst h; simp [addAll, add_assoc]
  · rw [Function.update_of_ne h]; simp [addAll, Ne.symm h]
theorem addAll_append {N : ℕ} (L L' : List (RName × ZMod N)) (ρ : Regs N) :
    addAll (L ++ L') ρ = addAll L' (addAll L ρ) := by
  funext r; simp [addAll, add_assoc]
theorem decode_addS (C : SymCircuit) (hC : C.WellFormed) (D : List Bool)
    (hlen : D.length = capacity C.wireCount C.depth) (r : RName) (hr : InLayout C r)
    (pos : Bool) (v : ℕ) (L : List (RName × ZMod (NC C))) (ρ0 : Regs (NC C))
    (hD : decode C D = addAll L ρ0) :
    decode C (writeReg D (regAddr C r) C.fieldWidth
      (if pos then (regVal D (regAddr C r) C.fieldWidth + v) % 2 ^ C.fieldWidth
       else (regVal D (regAddr C r) C.fieldWidth + (2 ^ C.fieldWidth - v % 2 ^ C.fieldWidth))
          % 2 ^ C.fieldWidth)) =
      addAll (L ++ [(r, sgnOf C pos * (v : ZMod (NC C)))]) ρ0 := by
  rw [decode_writeReg C hC D hlen r hr, addAll_snoc, ← hD, s5_cast_addS]
  have : decode C D r = (regVal D (regAddr C r) C.fieldWidth : ZMod (NC C)) := by
    simp [decode, hr]
  rw [this]; rfl
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace CS494
open CatalyticSorting494.Sorting
section
variable {N : ℕ}
theorem s5_sum_range_ite (n b : ℕ) (f : ℕ → ZMod N) :
    ((List.range n).map (fun i => if i = b then f i else 0)).sum = if b < n then f b else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    by_cases h1 : b < n
    · simp [h1, show b < n + 1 by omega, show n ≠ b by omega]
    · by_cases h2 : b = n
      · subst h2; simp
      · simp [h1, show ¬ b < n + 1 by omega, Ne.symm h2]
theorem s5_sum_map_zero {α : Type} (l : List α) (f : α → ZMod N) (h : ∀ a ∈ l, f a = 0) :
    (l.map f).sum = 0 := by
  rw [List.map_congr_left h]; simp
theorem s5_sum_map_congr {α : Type} (l : List α) (f g : α → ZMod N) (h : ∀ a ∈ l, f a = g a) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]
theorem s5_sum_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ZMod N) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
theorem s5_sum_range_zero (n : ℕ) : ((List.range n).map (fun _ => (0 : ZMod N))).sum = 0 := by
  simp
theorem s5_listsum_finset (n : ℕ) (f : ℕ → ZMod N) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
end
variable (C : SymCircuit)
def copyList (N : ℕ) (ℓ : ℕ) (s : ZMod N) (ρ : Regs N) : List (RName × ZMod N) :=
  (List.range ℓ).flatMap (fun lam => (List.range (C.layerSize lam)).map
    (fun i => (RName.out ⟨lam, i⟩ ℓ, s * ρ (.out ⟨lam, i⟩ (ℓ - 1)))))
def gateListIV (N : ℕ) (ℓ : ℕ) (s : ZMod N) (ρ : Regs N) : List (RName × ZMod N) :=
  (List.range (C.layerSize ℓ)).map (fun i =>
    (RName.out ⟨ℓ, i⟩ ℓ, s * ρ (.help ℓ i (gateIdx N ρ (gateAt C ⟨ℓ, i⟩) (ℓ - 1)))))
def helpList (N : ℕ) (ℓ : ℕ) (s : ZMod N) (ρ : Regs N) : List (RName × ZMod N) :=
  (List.range (C.layerSize ℓ)).flatMap (fun i =>
    (List.range ((gateAt C ⟨ℓ, i⟩).inputs.length + 1)).map (fun t =>
      (RName.help ℓ i ((gateIdx N ρ (gateAt C ⟨ℓ, i⟩) (ℓ - 1) + modOf (gateAt C ⟨ℓ, i⟩).inputs.length
          - t) % modOf (gateAt C ⟨ℓ, i⟩).inputs.length),
        s * (if (gateAt C ⟨ℓ, i⟩).table.getD t false then 1 else 0))))
def inList (N : ℕ) (x : List Bool) (s : ZMod N) : List (RName × ZMod N) :=
  (List.range C.numInputs).map (fun i =>
    (RName.out ⟨0, i⟩ 0, s * (if x.getD i false then 1 else 0)))
open Classical
theorem copyList_sum_help (N ℓ : ℕ) (s : ZMod N) (ρ : Regs N) (lam i a : ℕ) :
    ((copyList C N ℓ s ρ).map (fun p => if p.1 = .help lam i a then p.2 else 0)).sum = 0 := by
  unfold copyList
  rw [s5_sum_flatMap]
  apply s5_sum_map_zero; intro lam' _
  apply s5_sum_map_zero; intro p hp
  obtain ⟨i', -, rfl⟩ := List.mem_map.1 hp; simp
theorem copyList_sum_out (N ℓ : ℕ) (s : ZMod N) (ρ : Regs N) (v : NodeRef) (ℓ' : ℕ) :
    ((copyList C N ℓ s ρ).map (fun p => if p.1 = .out v ℓ' then p.2 else 0)).sum =
      if ℓ' = ℓ ∧ NodeOK C ℓ v then s * ρ (.out v (ℓ - 1)) else 0 := by
  unfold copyList
  rw [s5_sum_flatMap]
  obtain ⟨a, b⟩ := v
  by_cases hl : ℓ' = ℓ
  · subst hl
    rw [s5_sum_map_congr _ _ (fun lam => if lam = a then
        (if b < C.layerSize a then s * ρ (.out ⟨a, b⟩ (ℓ' - 1)) else 0) else 0)]
    · rw [s5_sum_range_ite]
      by_cases h1 : a < ℓ' <;> by_cases h2 : b < C.layerSize a
      · rw [if_pos h1, if_pos h2, if_pos (⟨rfl, h1, h2⟩ : ℓ' = ℓ' ∧ NodeOK C ℓ' ⟨a, b⟩)]
      · rw [if_pos h1, if_neg h2,
          if_neg (fun (h : ℓ' = ℓ' ∧ NodeOK C ℓ' ⟨a, b⟩) => h2 h.2.2)]
      · rw [if_neg h1, if_neg (fun (h : ℓ' = ℓ' ∧ NodeOK C ℓ' ⟨a, b⟩) => h1 h.2.1)]
      · rw [if_neg h1, if_neg (fun (h : ℓ' = ℓ' ∧ NodeOK C ℓ' ⟨a, b⟩) => h1 h.2.1)]
    · intro lam _
      by_cases hla : lam = a
      · subst hla
        rw [if_pos rfl, List.map_map]
        rw [s5_sum_map_congr _ _ (fun i => if i = b then s * ρ (.out ⟨lam, i⟩ (ℓ' - 1)) else 0),
          s5_sum_range_ite]
        intro i _
        by_cases hib : i = b
        · subst hib; simp
        · simp [hib]
      · rw [if_neg hla]
        apply s5_sum_map_zero; intro p hp
        obtain ⟨i', -, rfl⟩ := List.mem_map.1 hp; simp [hla]
  · rw [if_neg (fun (h : ℓ' = ℓ ∧ NodeOK C ℓ ⟨a, b⟩) => hl h.1)]
    apply s5_sum_map_zero; intro lam' _
    apply s5_sum_map_zero; intro p hp
    obtain ⟨i', -, rfl⟩ := List.mem_map.1 hp; simp [Ne.symm hl]
theorem gateListIV_sum_help (N ℓ : ℕ) (s : ZMod N) (ρ : Regs N) (lam i a : ℕ) :
    ((gateListIV C N ℓ s ρ).map (fun p => if p.1 = .help lam i a then p.2 else 0)).sum = 0 := by
  unfold gateListIV
  apply s5_sum_map_zero; intro p hp
  obtain ⟨i', -, rfl⟩ := List.mem_map.1 hp; simp
theorem gateListIV_sum_out (N ℓ : ℕ) (s : ZMod N) (ρ : Regs N) (v : NodeRef) (ℓ' : ℕ) :
    ((gateListIV C N ℓ s ρ).map (fun p => if p.1 = .out v ℓ' then p.2 else 0)).sum =
      if ℓ' = ℓ ∧ NodeOK C (ℓ + 1) v ∧ v.layer = ℓ then
          s * ρ (.help v.layer v.index (gateIdx N ρ (gateAt C v) (ℓ - 1))) else 0 := by
  unfold gateListIV
  obtain ⟨a, b⟩ := v
  by_cases hl : ℓ' = ℓ ∧ a = ℓ
  · obtain ⟨rfl, rfl⟩ := hl
    rw [List.map_map, s5_sum_map_congr _ _ (fun i => if i = b then
        s * ρ (.help a i (gateIdx N ρ (gateAt C ⟨a, i⟩) (a - 1))) else 0), s5_sum_range_ite]
    · by_cases h2 : b < C.layerSize a
      · rw [if_pos h2, if_pos (⟨rfl, ⟨by simp, h2⟩, rfl⟩ :
          a = a ∧ NodeOK C (a + 1) ⟨a, b⟩ ∧ (⟨a, b⟩ : NodeRef).layer = a)]
      · rw [if_neg h2, if_neg (fun (h : a = a ∧ NodeOK C (a + 1) ⟨a, b⟩ ∧
          (⟨a, b⟩ : NodeRef).layer = a) => h2 h.2.1.2)]
    · intro i _
      by_cases hib : i = b
      · subst hib; simp
      · simp [hib]
  · rw [if_neg (fun (h : ℓ' = ℓ ∧ NodeOK C (ℓ + 1) ⟨a, b⟩ ∧ (⟨a, b⟩ : NodeRef).layer = ℓ) =>
      hl ⟨h.1, h.2.2⟩)]
    apply s5_sum_map_zero; intro p hp
    obtain ⟨i', -, rfl⟩ := List.mem_map.1 hp
    simp only [RName.out.injEq, NodeRef.mk.injEq]
    rw [if_neg (by tauto)]
theorem inList_sum_help (N : ℕ) (x : List Bool) (s : ZMod N) (lam i a : ℕ) :
    ((inList C N x s).map (fun p => if p.1 = .help lam i a then p.2 else 0)).sum = 0 := by
  unfold inList
  apply s5_sum_map_zero; intro p hp
  obtain ⟨i', -, rfl⟩ := List.mem_map.1 hp; simp
theorem inList_sum_out (N : ℕ) (x : List Bool) (s : ZMod N) (v : NodeRef) (ℓ' : ℕ) :
    ((inList C N x s).map (fun p => if p.1 = .out v ℓ' then p.2 else 0)).sum =
      if ℓ' = 0 ∧ v.layer = 0 ∧ v.index < C.numInputs then
          s * (if x.getD v.index false then 1 else 0) else 0 := by
  unfold inList
  obtain ⟨a, b⟩ := v
  by_cases hl : ℓ' = 0 ∧ a = 0
  · obtain ⟨rfl, rfl⟩ := hl
    rw [List.map_map, s5_sum_map_congr _ _ (fun i => if i = b then
        s * (if x.getD i false then 1 else 0) else 0), s5_sum_range_ite]
    · by_cases h2 : b < C.numInputs
      · rw [if_pos h2, if_pos (⟨rfl, rfl, h2⟩ : 0 = 0 ∧ (⟨0, b⟩ : NodeRef).layer = 0 ∧
          (⟨0, b⟩ : NodeRef).index < C.numInputs)]
      · rw [if_neg h2, if_neg (fun (h : 0 = 0 ∧ (⟨0, b⟩ : NodeRef).layer = 0 ∧
          (⟨0, b⟩ : NodeRef).index < C.numInputs) => h2 h.2.2)]
    · intro i _
      by_cases hib : i = b
      · subst hib; simp
      · simp [hib]
  · rw [if_neg (fun (h : ℓ' = 0 ∧ (⟨a, b⟩ : NodeRef).layer = 0 ∧
      (⟨a, b⟩ : NodeRef).index < C.numInputs) => hl ⟨h.1, h.2.1⟩)]
    apply s5_sum_map_zero; intro p hp
    obtain ⟨i', -, rfl⟩ := List.mem_map.1 hp
    simp only [RName.out.injEq, NodeRef.mk.injEq]
    rw [if_neg (by tauto)]
theorem stepIn_eq_addAll (N : ℕ) (x : List Bool) (s : ZMod N) (ρ : Regs N) :
    stepIn C N x s ρ = addAll (inList C N x s) ρ := by
  funext r
  cases r with
  | help lam i a => simp only [addAll, inList_sum_help]; simp [stepIn]
  | out v ℓ' =>
    simp only [addAll, inList_sum_out]
    rw [stepIn_out]
    by_cases h : ℓ' = 0 ∧ v.layer = 0 ∧ v.index < C.numInputs
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, add_zero]
theorem stepV_eq_addAll (N ℓ : ℕ) (s : ZMod N) (ρ : Regs N) :
    stepV C N ℓ s ρ = addAll (gateListIV C N ℓ s ρ) ρ := by
  funext r
  cases r with
  | help lam i a => simp only [addAll, gateListIV_sum_help]; simp [stepV]
  | out v ℓ' =>
    simp only [addAll, gateListIV_sum_out]
    rw [stepV_out]
    by_cases h : ℓ' = ℓ ∧ NodeOK C (ℓ + 1) v ∧ v.layer = ℓ
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, add_zero]
theorem stepI_eq_addAll (N ℓ : ℕ) (s : ZMod N) (ρ : Regs N) :
    stepI C N ℓ s ρ = addAll (copyList C N ℓ s ρ ++ gateListIV C N ℓ s ρ) ρ := by
  funext r
  cases r with
  | help lam i a =>
    simp only [addAll, List.map_append, List.sum_append, copyList_sum_help, gateListIV_sum_help]
    simp [stepI]
  | out v ℓ' =>
    simp only [addAll, List.map_append, List.sum_append, copyList_sum_out, gateListIV_sum_out]
    rw [stepI_out]
    by_cases h1 : ℓ' = ℓ ∧ NodeOK C (ℓ + 1) v ∧ v.layer = ℓ
    · have h2 : ¬ (ℓ' = ℓ ∧ NodeOK C ℓ v) := fun h => by
        have := h.2.1; have := h1.2.2; omega
      rw [if_pos h1, if_pos h1, if_neg h2, zero_add]
    · rw [if_neg h1, if_neg h1, add_zero]
      by_cases h2 : ℓ' = ℓ ∧ NodeOK C ℓ v
      · rw [if_pos h2, if_pos h2]
      · rw [if_neg h2, if_neg h2, add_zero]
theorem s5_mod_sym (m j t a : ℕ) (hj : j < m) (ht : t < m) (ha : a < m) :
    (j + m - t) % m = a ↔ (a + t) % m = j % m := by
  rw [Nat.mod_eq_of_lt hj]
  rcases Nat.lt_or_ge j t with h2 | h2
  · have e1 : (j + m - t) % m = j + m - t := Nat.mod_eq_of_lt (by omega)
    rw [e1]
    rcases Nat.lt_or_ge (a + t) m with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]; omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]; omega
  · have e1 : (j + m - t) % m = j - t := by
      rw [show j + m - t = (j - t) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e1]
    rcases Nat.lt_or_ge (a + t) m with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]; omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]; omega
theorem modOf_pos (f : ℕ) : 0 < modOf f := by unfold modOf; positivity
theorem lt_modOf (f : ℕ) : f < modOf f := by
  unfold modOf; exact Nat.lt_pow_succ_log_self (by norm_num) f
theorem helpList_sum_out (N ℓ : ℕ) (s : ZMod N) (ρ : Regs N) (v : NodeRef) (ℓ' : ℕ) :
    ((helpList C N ℓ s ρ).map (fun p => if p.1 = .out v ℓ' then p.2 else 0)).sum = 0 := by
  unfold helpList
  rw [s5_sum_flatMap]
  apply s5_sum_map_zero; intro i' _
  apply s5_sum_map_zero; intro p hp
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp; simp
theorem helpList_sum_help (N ℓ : ℕ) (s : ZMod N) (ρ : Regs N) (lam i a : ℕ) :
    ((helpList C N ℓ s ρ).map (fun p => if p.1 = .help lam i a then p.2 else 0)).sum =
      if lam = ℓ ∧ NodeOK C (ℓ + 1) ⟨lam, i⟩ ∧ a < modOf (gateAt C ⟨lam, i⟩).inputs.length then
        s * (hitCount (gateAt C ⟨lam, i⟩) (gateIdx N ρ (gateAt C ⟨lam, i⟩) (ℓ - 1)) a : ZMod N)
      else 0 := by
  unfold helpList
  rw [s5_sum_flatMap]
  by_cases hl : lam = ℓ
  · subst hl
    set g := gateAt C ⟨lam, i⟩ with hg
    set m := modOf g.inputs.length
    set j := gateIdx N ρ g (lam - 1)
    have hin : ((List.range (g.inputs.length + 1)).map (fun t =>
        if ((RName.help lam i ((j + m - t) % m), s * (if g.table.getD t false then 1 else 0)) :
          RName × ZMod N).1 = .help lam i a then
          ((RName.help lam i ((j + m - t) % m), s * (if g.table.getD t false then 1 else 0)) :
            RName × ZMod N).2 else 0)).sum =
        if a < m then s * (hitCount g j a : ZMod N) else 0 := by
      have hjm : j < m := Nat.mod_lt _ (modOf_pos _)
      by_cases ha : a < m
      · rw [if_pos ha, hitCount, Finset.card_filter]
        push_cast
        rw [Finset.mul_sum, ← s5_listsum_finset]
        apply s5_sum_map_congr; intro t ht
        rw [List.mem_range] at ht
        have htm : t < m := lt_of_le_of_lt (Nat.lt_succ_iff.1 ht) (lt_modOf _)
        simp only [RName.help.injEq, true_and]
        by_cases h1 : (j + m - t) % m = a
        · have h2 := (s5_mod_sym m j t a hjm htm ha).1 h1
          have h2' : (a + t) % modOf g.inputs.length = j % modOf g.inputs.length := h2
          rw [if_pos h1]
          by_cases htb : g.table.getD t false = true
          · simp only [htb, h2', and_self, if_true]
          · simp only [htb, false_and, if_false]; simp
        · have h2 : ¬ (a + t) % m = j % m := fun h => h1 ((s5_mod_sym m j t a hjm htm ha).2 h)
          rw [if_neg h1, if_neg (fun h => h2 h.2), mul_zero]
      · rw [if_neg ha]
        apply s5_sum_map_zero; intro t _
        simp only [RName.help.injEq, true_and]
        rw [if_neg]
        intro h; exact ha (h ▸ Nat.mod_lt _ (modOf_pos _))
    rw [s5_sum_map_congr _ _ (fun i' => if i' = i then
        (if a < m then s * (hitCount g j a : ZMod N) else 0) else 0), s5_sum_range_ite]
    · by_cases h2 : i < C.layerSize lam
      · rw [if_pos h2]
        by_cases ha : a < m
        · rw [if_pos ha, if_pos (⟨rfl, ⟨by simp, h2⟩, ha⟩ :
            lam = lam ∧ NodeOK C (lam + 1) ⟨lam, i⟩ ∧ a < modOf (gateAt C ⟨lam, i⟩).inputs.length)]
        · rw [if_neg ha, if_neg (fun (h : lam = lam ∧ NodeOK C (lam + 1) ⟨lam, i⟩ ∧
            a < modOf (gateAt C ⟨lam, i⟩).inputs.length) => ha h.2.2)]
      · rw [if_neg h2, if_neg (fun (h : lam = lam ∧ NodeOK C (lam + 1) ⟨lam, i⟩ ∧
          a < modOf (gateAt C ⟨lam, i⟩).inputs.length) => h2 h.2.1.2)]
    · intro i' _
      by_cases hii : i' = i
      · subst hii; rw [if_pos rfl, List.map_map]; exact hin
      · rw [if_neg hii]
        apply s5_sum_map_zero; intro p hp
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
        simp [hii]
  · rw [if_neg (fun (h : lam = ℓ ∧ NodeOK C (ℓ + 1) ⟨lam, i⟩ ∧
      a < modOf (gateAt C ⟨lam, i⟩).inputs.length) => hl h.1)]
    apply s5_sum_map_zero; intro i' _
    apply s5_sum_map_zero; intro p hp
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp; simp [Ne.symm hl]
theorem stepIII_eq_addAll (N ℓ : ℕ) (s : ZMod N) (ρ : Regs N) :
    stepIII C N ℓ s ρ = addAll (copyList C N ℓ s ρ ++ helpList C N ℓ s ρ) ρ := by
  funext r
  cases r with
  | help lam i a =>
    simp only [addAll, List.map_append, List.sum_append, copyList_sum_help, helpList_sum_help,
      zero_add]
    rw [stepIII_help]
    split_ifs with h
    · rfl
    · rw [add_zero]
  | out v ℓ' =>
    simp only [addAll, List.map_append, List.sum_append, copyList_sum_out, helpList_sum_out,
      add_zero]
    rw [stepIII_out]
    split_ifs with h
    · rfl
    · rw [add_zero]
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace CS494
open CatalyticSorting494.Sorting
def noPop : Prog → Bool
  | .op (.pop _) => false
  | .op _ => true
  | .seq p q => noPop p && noPop q
  | .ite _ p q => noPop p && noPop q
  | .loop _ p => noPop p
def Bnd0 (W : ℕ) (st : St) : Prop := (∀ i, st.w i < 2 ^ W) ∧ st.ia < 2 ^ W ∧ st.da < 2 ^ W
theorem Bnd0.run {x : List Bool} {W S : ℕ} (hW : 2 ≤ 2 ^ W) {P : Prog} {st st' : St} {c : ℕ}
    (hr : Run x W S P st st' c) (hp : noPop P = true) (h : Bnd0 W st) : Bnd0 W st' := by
  induction hr with
  | @op o st hv =>
    obtain ⟨hw, hia, hda⟩ := h
    have hpos : 0 < 2 ^ W := by positivity
    have hset : ∀ (d : Wd) (v : ℕ), v < 2 ^ W → Bnd0 W (st.set d v) := by
      intro d v hv
      refine ⟨fun i => ?_, hia, hda⟩
      simp only [St.set, Function.update_apply]
      split_ifs
      · exact hv
      · exact hw i
    cases o with
    | zero d => exact hset d 0 hpos
    | inc d => exact hset _ _ (Nat.mod_lt _ hpos)
    | dec d => exact hset _ _ (Nat.mod_lt _ hpos)
    | add d a b => exact hset _ _ (Nat.mod_lt _ hpos)
    | sub d a b => exact hset _ _ (Nat.mod_lt _ hpos)
    | copy d a => exact hset _ _ (hw a)
    | shl d a => exact hset _ _ (Nat.mod_lt _ hpos)
    | shr d a => exact hset _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (hw a))
    | band d a b => exact hset _ _ (lt_of_le_of_lt Nat.and_le_left (hw a))
    | bor d a b => exact hset _ _ (Nat.or_lt_two_pow (hw a) (hw b))
    | bxor d a b => exact hset _ _ (Nat.xor_lt_two_pow (hw a) (hw b))
    | lt d a b => exact hset _ _ (by split_ifs <;> omega)
    | eqz d a => exact hset _ _ (by split_ifs <;> omega)
    | nez d a => exact hset _ _ (by split_ifs <;> omega)
    | setIA a => exact ⟨hw, hw a, hda⟩
    | getIA d => exact hset _ _ hia
    | incIA => exact ⟨hw, Nat.mod_lt _ hpos, hda⟩
    | setDA a => exact ⟨hw, hia, hw a⟩
    | getDA d => exact hset _ _ hda
    | incDA => exact ⟨hw, hia, Nat.mod_lt _ hpos⟩
    | readIn d => exact hset _ _ (by split_ifs <;> omega)
    | readD d => exact hset _ _ (by split_ifs <;> omega)
    | writeD a => exact ⟨hw, hia, hda⟩
    | push c => exact ⟨hw, hia, hda⟩
    | pop d => simp [noPop] at hp
  | seq _ _ ih1 ih2 =>
    simp only [noPop, Bool.and_eq_true] at hp; exact ih2 hp.2 (ih1 hp.1 h)
  | iteT _ _ ih => simp only [noPop, Bool.and_eq_true] at hp; exact ih hp.1 h
  | iteF _ _ ih => simp only [noPop, Bool.and_eq_true] at hp; exact ih hp.2 h
  | loopF _ => exact h
  | loopT _ _ _ ih1 ih2 => exact ih2 hp (ih1 hp h)
theorem Bnd0.apply {x : List Bool} {W : ℕ} (S : ℕ) (hW : 2 ≤ 2 ^ W) {st : St} (o : Op)
    (hp : noPop (.op o) = true) (h : Bnd0 W st) : Bnd0 W (o.apply x W st) := by
  cases o
  case pop => simp [noPop] at hp
  case push => exact h
  all_goals exact Bnd0.run (S := S) hW (Run.op trivial) hp h
namespace WP
variable {x : List Bool} {W S : ℕ}
theorem specThen {P Q : Prog} {pre : St → Prop} {post : St → St → Prop} {cost : St → ℕ}
    {st : St} {R : St → ℕ → Prop} (h : Spec x W S P pre post cost) (hp : pre st)
    (k : ∀ s1 c1, Run x W S P st s1 c1 → post st s1 → c1 ≤ cost st →
      WP x W S Q s1 (fun s2 c2 => R s2 (c1 + c2))) : WP x W S (.seq P Q) st R := by
  obtain ⟨s1, c1, hr, hpo, hc⟩ := h st hp
  obtain ⟨s2, c2, hr2, hR⟩ := k s1 c1 hr hpo hc
  exact ⟨s2, c1 + c2, Run.seq hr hr2, hR⟩
theorem opThen {o : Op} {Q : Prog} {st : St} {R : St → ℕ → Prop} (hv : o.Valid S st)
    (k : WP x W S Q (o.apply x W st) (fun s2 c2 => R s2 (opCost W S + c2))) :
    WP x W S (.seq (.op o) Q) st R := by
  obtain ⟨s2, c2, hr2, hR⟩ := k
  exact ⟨s2, _, Run.seq (Run.op hv) hr2, hR⟩
theorem wpThen {P Q : Prog} {st : St} {R : St → ℕ → Prop} {mid : St → ℕ → Prop}
    (h : WP x W S P st mid)
    (k : ∀ s1 c1, mid s1 c1 → WP x W S Q s1 (fun s2 c2 => R s2 (c1 + c2))) :
    WP x W S (.seq P Q) st R := by
  obtain ⟨s1, c1, hr, hm⟩ := h
  obtain ⟨s2, c2, hr2, hR⟩ := k s1 c1 hm
  exact ⟨s2, c1 + c2, Run.seq hr hr2, hR⟩
end WP
@[simp] theorem St.s5_set_w (st : St) (d i : Wd) (v : ℕ) :
    (st.set d v).w i = if i = d then v else st.w i := by
  simp [St.set, Function.update_apply]
@[simp] theorem St.s5_set_ia (st : St) (d : Wd) (v : ℕ) : (st.set d v).ia = st.ia := rfl
@[simp] theorem St.s5_set_da (st : St) (d : Wd) (v : ℕ) : (st.set d v).da = st.da := rfl
@[simp] theorem St.s5_set_dirty (st : St) (d : Wd) (v : ℕ) : (st.set d v).dirty = st.dirty := rfl
@[simp] theorem St.s5_set_stk (st : St) (d : Wd) (v : ℕ) : (st.set d v).stk = st.stk := rfl
section
variable (C : SymCircuit) (xin : List Bool)
def Fr (st st' : St) : Prop := (∀ i : Wd, i.val < 19 → st'.w i = st.w i) ∧ st'.stk = st.stk
theorem Fr.refl (st : St) : Fr st st := ⟨fun _ _ => rfl, rfl⟩
theorem Fr.trans {a b c : St} (h1 : Fr a b) (h2 : Fr b c) : Fr a c :=
  ⟨fun i hi => (h2.1 i hi).trans (h1.1 i hi), h2.2.trans h1.2⟩
theorem Fr.of_keep {st st' : St} {P : Wd → Prop} (h : KeepW P st st')
    (hP : ∀ i : Wd, P i → 19 ≤ i.val) (hs : st'.stk = st.stk) : Fr st st' :=
  ⟨fun i hi => h i (fun hp => by have := hP i hp; omega), hs⟩
theorem Ctx.mac {st : St} (h : Ctx C xin (wOf C) st) : MacCtx (wOf C) st where
  one := h.w12
  K_pos := by rw [show KW = 7 from rfl, h.w7]; exact fw_pos C
  P2 := by rw [show KW = 7 from rfl, show P2W = 8 from rfl, h.w8, h.w7]
  KW_lt := by
    rw [show KW = 7 from rfl, h.w7, wOf]; have := fw_pos C; omega
  LW_lt := by
    rw [show LW = 0 from rfl, h.w0, wOf]; have := fw_pos C; omega
theorem Ctx.bnd0 {st : St} (h : Ctx C xin (wOf C) st) : Bnd0 (wOf C) st :=
  ⟨by rw [← h.W_eq]; exact h.bound, by rw [← h.W_eq]; exact h.ia_lt,
    by rw [← h.W_eq]; exact h.da_lt⟩
theorem Ctx.update {st st' : St} (h : Ctx C xin (wOf C) st) (hf : Fr st st')
    (hb : Bnd0 (wOf C) st') (hl : st'.dirty.length = st.dirty.length) :
    Ctx C xin (wOf C) st' where
  wf := h.wf
  xlen := h.xlen
  W_eq := rfl
  bound := hb.1
  ia_lt := hb.2.1
  da_lt := hb.2.2
  dlen := hl.trans h.dlen
  w0 := (hf.1 0 (by decide)).trans h.w0
  w1 := (hf.1 1 (by decide)).trans h.w1
  w2 := (hf.1 2 (by decide)).trans h.w2
  w3 := (hf.1 3 (by decide)).trans h.w3
  w4 := (hf.1 4 (by decide)).trans h.w4
  w5 := (hf.1 5 (by decide)).trans h.w5
  w7 := (hf.1 7 (by decide)).trans h.w7
  w8 := (hf.1 8 (by decide)).trans h.w8
  w9 := (hf.1 9 (by decide)).trans h.w9
  w10 := (hf.1 10 (by decide)).trans h.w10
  w11 := (hf.1 11 (by decide)).trans h.w11
  w12 := (hf.1 12 (by decide)).trans h.w12
theorem wOf_two_le : 2 ≤ 2 ^ (wOf C) := by
  have := fw_pos C
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (wOf C) := Nat.pow_le_pow_right (by norm_num) (by unfold wOf; omega)
def U5 (W S : ℕ) : ℕ := (W + 2) * stepC W S
theorem stepC_le_U (W S : ℕ) : stepC W S ≤ U5 W S := by
  unfold U5; nlinarith [Nat.zero_le (stepC W S)]
theorem opCost_le_U (W S : ℕ) : opCost W S ≤ U5 W S :=
  le_trans (by unfold stepC; omega) (stepC_le_U W S)
theorem ctl_le_U (W S : ℕ) : ctlCost ≤ U5 W S :=
  le_trans (by unfold stepC; omega) (stepC_le_U W S)
theorem mul_cost_le (W S : ℕ) : 10 * (W + 2) * stepC W S = 10 * U5 W S := by unfold U5; ring
theorem field_cost_le {W S L : ℕ} (hL : L < W) : 10 * (L + 2) * stepC W S ≤ 10 * U5 W S := by
  unfold U5; rw [← mul_assoc]; apply Nat.mul_le_mul_right; omega
theorem add_cost_le {W S L : ℕ} (hL : L < W) : 20 * (L + 2) * stepC W S ≤ 20 * U5 W S := by
  unfold U5; rw [← mul_assoc]; apply Nat.mul_le_mul_right; omega
end
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace CS494
open CatalyticSorting494.Sorting
theorem raddr_arith (L dd A B V Wp : ℕ) (hL : 1 ≤ L)
    (h : 2 ^ L + L * (B + 2 ^ L * A + 2 ^ L * (dd + 1) * V) + L < Wp) :
    2 ^ L * A < Wp ∧ 2 ^ L * (dd + 1) * V < Wp ∧
    ((2 ^ L * A + B) % Wp + 2 ^ L * (dd + 1) * V) % Wp = B + 2 ^ L * A + 2 ^ L * (dd + 1) * V ∧
    L * (B + 2 ^ L * A + 2 ^ L * (dd + 1) * V) < Wp ∧
    (2 ^ L + L * (B + 2 ^ L * A + 2 ^ L * (dd + 1) * V)) % Wp =
      2 ^ L + L * (B + 2 ^ L * A + 2 ^ L * (dd + 1) * V) := by
  generalize 2 ^ L * A = PA at *
  generalize 2 ^ L * (dd + 1) * V = PV at *
  generalize (2 : ℕ) ^ L = P at *
  have hX : B + PA + PV ≤ L * (B + PA + PV) := Nat.le_mul_of_pos_left _ hL
  generalize L * (B + PA + PV) = LX at *
  refine ⟨by omega, by omega, ?_, by omega, Nat.mod_eq_of_lt (by omega)⟩
  rw [Nat.mod_eq_of_lt (show PA + B < Wp by omega), Nat.mod_eq_of_lt (by omega)]; omega
theorem KeepW.trans' {A B : Wd → Prop} {s0 s1 s2 : St} (h1 : KeepW A s0 s1) (h2 : KeepW B s1 s2) :
    KeepW (fun j => A j ∨ B j) s0 s2 := fun j hj =>
  (h2 j (fun h => hj (Or.inr h))).trans (h1 j (fun h => hj (Or.inl h)))
theorem KeepW.mono' {A B : Wd → Prop} {s0 s1 : St} (h : KeepW A s0 s1) (hAB : ∀ j, A j → B j) :
    KeepW B s0 s1 := fun j hj => h j (fun h' => hj (hAB j h'))
theorem s5_nor {a b : Wd} {P : Prop} (h1 : a ≠ b) (h2 : ¬ P) : ¬ (a = b ∨ P) := by
  rintro (h | h); exacts [h1 h, h2 h]
theorem KeepW.set' (st : St) (d : Wd) (v : ℕ) : KeepW (fun j => j = d) st (st.set d v) :=
  fun j hj => by simp [hj]
section
variable (C : SymCircuit) (xin : List Bool) (S : ℕ)
theorem rAddr_lt (hC : C.WellFormed) (v : NodeRef) (ℓ : ℕ) (hin : InLayout C (.out v ℓ)) :
    rAddr C.fieldWidth C.depth v ℓ + C.fieldWidth < 2 ^ (wOf C) :=
  lt_of_le_of_lt (regAddr_bound C hC _ hin) (capacity_lt C)
theorem raddr_wp (d lam i lev : Wd) (hd : ¬ IsScr d) (hlS : ¬ IsScr lam)
    (hi35 : i ≠ 35) (hv35 : lev ≠ 35)
    (hiS : ¬ IsScr i) (hvS : ¬ IsScr lev)
    {st : St} (hc : Ctx C xin (wOf C) st)
    (hin : InLayout C (.out ⟨st.w lam, st.w i⟩ (st.w lev))) {Q : St → ℕ → Prop}
    (hQ : ∀ st' c, st'.w d = rAddr C.fieldWidth C.depth ⟨st.w lam, st.w i⟩ (st.w lev) →
      KeepW (fun j => j = d ∨ j = 19 ∨ j = 35 ∨ IsScr j) st st' → st'.ia = st.ia →
      st'.da = st.da → st'.dirty = st.dirty → st'.stk = st.stk → Bnd0 (wOf C) st' →
      c ≤ 40 * U5 (wOf C) S → Q st' c) :
    WP (C.encode xin) (wOf C) S (raddrP d lam i lev) st Q := by
  have hb := hc.bnd0
  have h2W := wOf_two_le C
  have hlt := rAddr_lt C hc.wf _ _ hin
  have hL := fw_pos C
  have e8 : st.w P2W = 2 ^ C.fieldWidth := hc.w8
  have e9 : st.w 9 = 2 ^ C.fieldWidth * (C.depth + 1) := hc.w9
  have e7 : st.w KW = C.fieldWidth := hc.w7
  have e10 : st.w 10 = 2 ^ C.fieldWidth := hc.w10
  obtain ⟨hpA, hpV, hsl, hLs, hfin⟩ := raddr_arith C.fieldWidth C.depth (st.w lam) (st.w i)
    (st.w lev) (2 ^ wOf C) hL hlt
  have hU := stepC_le_U (wOf C) S
  have hop := opCost_le_U (wOf C) S
  have hmc := mul_cost_le (wOf C) S
  unfold raddrP; simp only [seqs]
  refine WP.specThen (mulW_spec 35 P2W lam (by decide) (fun h => hlS (h ▸ by decide)))
    ⟨hb.1, by rw [e8]; exact hpA⟩ (fun s1 c1 hr1 ⟨v1, k1, ia1, da1, d1, sk1⟩ hc1 => ?_)
  have hb1 := Bnd0.run h2W hr1 rfl hb
  refine WP.opThen trivial ?_
  have hb2 := Bnd0.apply (x := C.encode xin) S h2W (.add 35 35 i) rfl hb1
  generalize hs2 : Op.apply (C.encode xin) (wOf C) s1 (.add 35 35 i) = s2 at hb2 ⊢
  have k2 : KeepW (fun j => j = 35) s1 s2 := by intro j hj; rw [← hs2]; simp [Op.apply, hj]
  have v2 : s2.w 35 = (s1.w 35 + s1.w i) % 2 ^ wOf C := by rw [← hs2]; simp [Op.apply]
  have ia2 : s2.ia = s1.ia := by rw [← hs2]; simp [Op.apply]
  have da2 : s2.da = s1.da := by rw [← hs2]; simp [Op.apply]
  have d2 : s2.dirty = s1.dirty := by rw [← hs2]; simp [Op.apply]
  have sk2 : s2.stk = s1.stk := by rw [← hs2]; simp [Op.apply]
  refine WP.specThen (mulW_spec 19 9 lev (by decide) (fun h => hvS (h ▸ by decide)))
    ⟨hb2.1, ?_⟩ (fun s3 c3 hr3 ⟨v3, k3, ia3, da3, d3, sk3⟩ hc3 => ?_)
  · rw [k2 9 (by decide), k2 lev hv35, k1 9 (by decide), k1 lev (s5_nor hv35 hvS), e9]; exact hpV
  have hb3 := Bnd0.run h2W hr3 rfl hb2
  refine WP.opThen trivial ?_
  have hb4 := Bnd0.apply (x := C.encode xin) S h2W (.add 35 35 19) rfl hb3
  generalize hs4 : Op.apply (C.encode xin) (wOf C) s3 (.add 35 35 19) = s4 at hb4 ⊢
  have k4 : KeepW (fun j => j = 35) s3 s4 := by intro j hj; rw [← hs4]; simp [Op.apply, hj]
  have v4 : s4.w 35 = (s3.w 35 + s3.w 19) % 2 ^ wOf C := by rw [← hs4]; simp [Op.apply]
  have ia4 : s4.ia = s3.ia := by rw [← hs4]; simp [Op.apply]
  have da4 : s4.da = s3.da := by rw [← hs4]; simp [Op.apply]
  have d4 : s4.dirty = s3.dirty := by rw [← hs4]; simp [Op.apply]
  have sk4 : s4.stk = s3.stk := by rw [← hs4]; simp [Op.apply]
  have w35 : s4.w 35 = st.w i + 2 ^ C.fieldWidth * st.w lam +
      2 ^ C.fieldWidth * (C.depth + 1) * st.w lev := by
    rw [v4, k3 35 (by decide), v2, v1, v3, k2 9 (by decide), k2 lev hv35, k1 9 (by decide),
      k1 lev (s5_nor hv35 hvS), k1 i (s5_nor hi35 hiS), e8, e9]
    exact hsl
  refine WP.specThen (mulW_spec 19 KW 35 (by decide) (by decide)) ⟨hb4.1, ?_⟩
    (fun s5 c5 hr5 ⟨v5, k5, ia5, da5, d5, sk5⟩ hc5 => ?_)
  · rw [w35, k4 KW (by decide), k3 KW (by decide), k2 KW (by decide), k1 KW (by decide), e7]
    exact hLs
  have hb5 := Bnd0.run h2W hr5 rfl hb4
  refine WP.op trivial ?_
  apply hQ
  · simp only [Op.apply, St.s5_set_w, if_true]
    rw [v5, w35, k5 10 (by decide), k4 10 (by decide), k3 10 (by decide), k2 10 (by decide),
      k1 10 (by decide), k4 KW (by decide), k3 KW (by decide), k2 KW (by decide), k1 KW (by decide),
      e7, e10]
    exact hfin
  · intro j hj
    simp only [not_or] at hj
    obtain ⟨hjd, hj19, hj35, hjS⟩ := hj
    simp only [Op.apply, St.s5_set_w, if_neg hjd]
    rw [k5 j (s5_nor hj19 hjS), k4 j hj35, k3 j (s5_nor hj19 hjS), k2 j hj35, k1 j (s5_nor hj35 hjS)]
  · simp only [Op.apply, St.s5_set_ia]; rw [ia5, ia4, ia3, ia2, ia1]
  · simp only [Op.apply, St.s5_set_da]; rw [da5, da4, da3, da2, da1]
  · simp only [Op.apply, St.s5_set_dirty]; rw [d5, d4, d3, d2, d1]
  · simp only [Op.apply, St.s5_set_stk]; rw [sk5, sk4, sk3, sk2, sk1]
  · exact Bnd0.apply S h2W _ rfl hb5
  · omega
end
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace CS494
open CatalyticSorting494.Sorting
namespace WP
variable {x : List Bool} {W S : ℕ}
theorem setThen {o : Op} {Q : Prog} {st : St} {d : Wd} {v : ℕ} {R : St → ℕ → Prop}
    (he : o.apply x W st = st.set d v) (hv : o.Valid S st)
    (k : WP x W S Q (st.set d v) (fun s2 c2 => R s2 (opCost W S + c2))) :
    WP x W S (.seq (.op o) Q) st R := by
  rw [← he] at k; exact WP.opThen hv k
theorem setLast {o : Op} {st : St} {d : Wd} {v : ℕ} {R : St → ℕ → Prop}
    (he : o.apply x W st = st.set d v) (hv : o.Valid S st)
    (k : R (st.set d v) (opCost W S)) : WP x W S (.op o) st R := by
  rw [← he] at k; exact WP.op hv k
end WP
theorem Bnd0.set' {W : ℕ} {st : St} (h : Bnd0 W st) (d : Wd) (v : ℕ) (hv : v < 2 ^ W) :
    Bnd0 W (st.set d v) := by
  refine ⟨fun i => ?_, h.2.1, h.2.2⟩
  simp only [St.s5_set_w]; split_ifs
  · exact hv
  · exact h.1 i
theorem KeepW.setK (st : St) (d : Wd) (v : ℕ) {P : Wd → Prop} (hd : P d) :
    KeepW P st (st.set d v) := fun j hj => by
  have : j ≠ d := fun h => hj (h ▸ hd)
  simp [this]
theorem scr19 {j : Wd} (h : IsScr j) : 19 ≤ j.val := by unfold IsScr at h; omega
section
variable (C : SymCircuit) (xin : List Bool) (S : ℕ)
theorem Ctx.upd {st st' : St} {P : Wd → Prop} (hc : Ctx C xin (wOf C) st) (hk : KeepW P st st')
    (hP : ∀ j, P j → 19 ≤ j.val) (hs : st'.stk = st.stk) (hb : Bnd0 (wOf C) st')
    (hl : st'.dirty.length = st.dirty.length) : Ctx C xin (wOf C) st' :=
  Ctx.update C xin hc (Fr.of_keep hk hP hs) hb hl
theorem regAddr_lt (hC : C.WellFormed) (r : RName) (hr : InLayout C r) :
    regAddr C r + C.fieldWidth < 2 ^ (wOf C) :=
  lt_of_le_of_lt (regAddr_bound C hC r hr) (capacity_lt C)
theorem regRead_wp (d a : Wd) (hd : ¬ IsScr d) (hdK : d ≠ KW) (had : a ≠ d)
    {st : St} (hc : Ctx C xin (wOf C) st) (r : RName) (hr : InLayout C r)
    (ha : st.w a = regAddr C r) {Q : St → ℕ → Prop}
    (hQ : ∀ st' c, st'.w d = (decode C st.dirty r).val →
      KeepW (fun j => j = d ∨ IsScr j) st st' → st'.ia = st.ia → st'.dirty = st.dirty →
      st'.stk = st.stk → Bnd0 (wOf C) st' → c ≤ 10 * U5 (wOf C) S → Q st' c) :
    WP (C.encode xin) (wOf C) S (regRead d a) st Q := by
  have hb := hc.bnd0
  have hlt := regAddr_lt C hc.wf r hr
  refine WP.ofSpec (regRead_spec d a hd hdK had) ⟨hc.mac, hb.1, ?_⟩ (fun s c hrun ⟨v, k, ia, dd, sk⟩ hcost => ?_)
  · rw [ha, show KW = 7 from rfl, hc.w7]; exact hlt
  refine hQ s c ?_ k ia dd sk (Bnd0.run (wOf_two_le C) hrun rfl hb) ?_
  · rw [v, ha, show KW = 7 from rfl, hc.w7]
    simp only [decode, if_pos hr, ZMod.val_natCast]
    exact (Nat.mod_eq_of_lt (s5_regVal_lt _ _ _)).symm
  · have := field_cost_le (W := wOf C) (S := S) (L := C.fieldWidth) (by unfold wOf; have := fw_pos C; omega)
    rw [show KW = 7 from rfl, hc.w7] at hcost; omega
theorem regAddS_wp (pos : Bool) (a v : Wd) (ha : ¬ IsScr a) (hv : ¬ IsScr v)
    {st : St} (hc : Ctx C xin (wOf C) st) (r : RName) (hr : InLayout C r)
    (haddr : st.w a = regAddr C r) (L : List (RName × ZMod (NC C))) (ρ0 : Regs (NC C))
    (hD : decode C st.dirty = addAll L ρ0) {Q : St → ℕ → Prop}
    (hQ : ∀ st' c, decode C st'.dirty = addAll (L ++ [(r, sgnOf C pos * (st.w v : ZMod (NC C)))]) ρ0 →
      RegFrame C st.dirty st'.dirty → KeepW IsScr st st' → st'.ia = st.ia →
      st'.stk = st.stk → Bnd0 (wOf C) st' → c ≤ 20 * U5 (wOf C) S → Q st' c) :
    WP (C.encode xin) (wOf C) S (regAddS pos a v) st Q := by
  have hb := hc.bnd0
  have hlt := regAddr_lt C hc.wf r hr
  have hcap := regAddr_bound C hc.wf r hr
  have hK : st.w KW = C.fieldWidth := by rw [show KW = 7 from rfl, hc.w7]
  refine WP.ofSpec (regAddS_spec pos a v ha hv) ⟨hc.mac, hb.1, ?_, ?_⟩
    (fun s c hrun ⟨dd, k, ia, sk⟩ hcost => ?_)
  · rw [haddr, hK, hc.dlen]; exact hcap
  · rw [haddr, hK]; exact hlt
  have hnp : noPop (regAddS pos a v) = true := by cases pos <;> rfl
  rw [haddr, hK] at dd
  refine hQ s c ?_ ?_ k ia sk (Bnd0.run (wOf_two_le C) hrun hnp hb) ?_
  · rw [dd]; exact decode_addS C hc.wf st.dirty hc.dlen r hr pos (st.w v) L ρ0 hD
  · rw [dd]; exact regFrame_writeReg C st.dirty r hr _
  · have := add_cost_le (W := wOf C) (S := S) (L := C.fieldWidth) (by unfold wOf; have := fw_pos C; omega)
    rw [hK] at hcost; omega
theorem haddr_arith (H L X Wp : ℕ) (hL : 1 ≤ L) (h : H + L * X + L < Wp) :
    X < Wp ∧ L * X < Wp ∧ (H + L * X) % Wp = H + L * X := by
  have : X ≤ L * X := Nat.le_mul_of_pos_left _ hL
  exact ⟨by omega, by omega, Nat.mod_eq_of_lt (by omega)⟩
theorem haddr_wp (d pos a : Wd) {st : St} (hc : Ctx C xin (wOf C) st)
    (hlt : hBase C.fieldWidth C.depth + C.fieldWidth * (st.w pos + st.w a) + C.fieldWidth <
      2 ^ wOf C) {Q : St → ℕ → Prop}
    (hQ : ∀ st' c, st'.w d = hBase C.fieldWidth C.depth + C.fieldWidth * (st.w pos + st.w a) →
      KeepW (fun j => j = d ∨ j = 19 ∨ j = 35 ∨ IsScr j) st st' → st'.ia = st.ia →
      st'.da = st.da → st'.dirty = st.dirty → st'.stk = st.stk → Bnd0 (wOf C) st' →
      c ≤ 20 * U5 (wOf C) S → Q st' c) :
    WP (C.encode xin) (wOf C) S (haddrP d pos a) st Q := by
  have hb := hc.bnd0
  have h2W := wOf_two_le C
  obtain ⟨hX, hLX, hfin⟩ := haddr_arith _ _ _ _ (fw_pos C) hlt
  have hU := stepC_le_U (wOf C) S
  have hop := opCost_le_U (wOf C) S
  have hmc := mul_cost_le (wOf C) S
  unfold haddrP; simp only [seqs]
  have hm : (st.w pos + st.w a) % 2 ^ wOf C = st.w pos + st.w a := Nat.mod_eq_of_lt hX
  refine WP.setThen (d := 35) (v := (st.w pos + st.w a) % 2 ^ wOf C) rfl trivial ?_
  rw [hm]
  have hb1 := Bnd0.set' hb 35 _ hX
  have nK : (KW : Wd) ≠ 35 := by decide
  refine WP.specThen (mulW_spec 19 KW 35 (by decide) (by decide)) ⟨hb1.1, ?_⟩
    (fun s1 c1 hr1 ⟨v1, k1, ia1, da1, d1, sk1⟩ hc1 => ?_)
  · simp only [St.s5_set_w, if_neg nK, if_true]
    rw [show KW = 7 from rfl, hc.w7]; exact hLX
  have hb2 := Bnd0.run h2W hr1 rfl hb1
  refine WP.setLast (d := d) (v := (s1.w 11 + s1.w 19) % 2 ^ wOf C) rfl trivial ?_
  have e11 : s1.w 11 = hBase C.fieldWidth C.depth := by
    rw [k1 11 (by decide)]; simp only [St.s5_set_w]; exact hc.w11
  have e19 : s1.w 19 = C.fieldWidth * (st.w pos + st.w a) := by
    rw [v1]; simp only [St.s5_set_w, if_neg nK, if_true]; rw [show KW = 7 from rfl, hc.w7]
  apply hQ
  · simp only [St.s5_set_w, if_true]; rw [e11, e19]; exact hfin
  · intro j hj
    simp only [not_or] at hj
    obtain ⟨hjd, hj19, hj35, hjS⟩ := hj
    simp only [St.s5_set_w, if_neg hjd]
    rw [k1 j (s5_nor hj19 hjS)]; simp only [St.s5_set_w, if_neg hj35]
  · simp only [St.s5_set_ia]; rw [ia1]; rfl
  · simp only [St.s5_set_da]; rw [da1]; rfl
  · simp only [St.s5_set_dirty]; rw [d1]; rfl
  · simp only [St.s5_set_stk]; rw [sk1]; rfl
  · exact Bnd0.set' hb2 d _ (Nat.mod_lt _ (by positivity))
  · omega
theorem skip_arith (I L f Wp : ℕ) (hL : 1 ≤ L) (h : I + (L + 2 * L * f + (f + 1)) < Wp) :
    I + L < Wp ∧ L * f < Wp ∧ 2 * (L * f) < Wp ∧ 2 * (L * f) + f < Wp ∧
      2 * (L * f) + f + 1 < Wp ∧ I + L + (2 * (L * f) + f + 1) < Wp := by
  have : f ≤ L * f := Nat.le_mul_of_pos_left _ hL
  have e : 2 * L * f = 2 * (L * f) := by ring
  rw [e] at h
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
theorem skipGate_wp {st : St} (hc : Ctx C xin (wOf C) st) (f : ℕ)
    (hf : fieldVal (C.encode xin) st.ia C.fieldWidth = f)
    (hlt : st.ia + (C.fieldWidth + 2 * C.fieldWidth * f + (f + 1)) < 2 ^ wOf C)
    {Q : St → ℕ → Prop}
    (hQ : ∀ st' c, st'.ia = st.ia + (C.fieldWidth + 2 * C.fieldWidth * f + (f + 1)) →
      st'.w 24 = f → KeepW (fun j => j = 19 ∨ j = 24 ∨ j = 35 ∨ IsScr j) st st' →
      st'.da = st.da → st'.dirty = st.dirty → st'.stk = st.stk → Bnd0 (wOf C) st' →
      c ≤ 30 * U5 (wOf C) S → Q st' c) :
    WP (C.encode xin) (wOf C) S skipGate st Q := by
  have hb := hc.bnd0
  have h2W := wOf_two_le C
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := skip_arith st.ia C.fieldWidth f _ (fw_pos C) hlt
  have hU := stepC_le_U (wOf C) S
  have hop := opCost_le_U (wOf C) S
  have hmc := mul_cost_le (wOf C) S
  have hfc := field_cost_le (W := wOf C) (S := S) (L := C.fieldWidth)
    (by unfold wOf; have := fw_pos C; omega)
  have hL : st.w LW = C.fieldWidth := by rw [show LW = 0 from rfl, hc.w0]
  unfold skipGate; simp only [seqs]
  refine WP.specThen (readField_spec 24 (by decide) (by decide)) ⟨hc.mac, hb.1, by rw [hL]; exact a1⟩
    (fun s1 c1 hr1 ⟨v1, k1, ia1, da1, d1, sk1⟩ hc1 => ?_)
  have hb1 := Bnd0.run h2W hr1 rfl hb
  rw [hL, hf] at v1; rw [hL] at ia1 hc1
  have hL1 : s1.w LW = C.fieldWidth := by rw [k1 LW (by decide), hL]
  refine WP.specThen (mulW_spec 35 LW 24 (by decide) (by decide)) ⟨hb1.1, by rw [hL1, v1]; exact a2⟩
    (fun s2 c2 hr2 ⟨v2, k2, ia2, da2, d2, sk2⟩ hc2 => ?_)
  have hb2 := Bnd0.run h2W hr2 rfl hb1
  rw [hL1, v1] at v2
  have w24 : s2.w 24 = f := by rw [k2 24 (by decide), v1]
  refine WP.setThen (d := 35) (v := (2 * s2.w 35) % 2 ^ wOf C) rfl trivial ?_
  refine WP.setThen (d := 35) (v := ((s2.set 35 ((2 * s2.w 35) % 2 ^ wOf C)).w 35 +
    (s2.set 35 ((2 * s2.w 35) % 2 ^ wOf C)).w 24) % 2 ^ wOf C) rfl trivial ?_
  have n2435 : (24 : Wd) ≠ 35 := by decide
  have n3519 : (35 : Wd) ≠ 19 := by decide
  have n2419 : (24 : Wd) ≠ 19 := by decide
  simp only [St.s5_set_w, if_true, St.set_set, if_neg n2435]
  rw [w24, v2, Nat.mod_eq_of_lt a3, Nat.mod_eq_of_lt a4]
  refine WP.setThen (d := 35) (v := ((s2.set 35 (2 * (C.fieldWidth * f) + f)).w 35 + 1) % 2 ^ wOf C)
    rfl trivial ?_
  simp only [St.s5_set_w, if_true, St.set_set]
  rw [Nat.mod_eq_of_lt a5]
  refine WP.setThen (d := 19) (v := (s2.set 35 (2 * (C.fieldWidth * f) + f + 1)).ia) rfl trivial ?_
  simp only [St.s5_set_ia]
  refine WP.setThen (d := 19) (v := (((s2.set 35 (2 * (C.fieldWidth * f) + f + 1)).set 19 s2.ia).w 19 +
    ((s2.set 35 (2 * (C.fieldWidth * f) + f + 1)).set 19 s2.ia).w 35) % 2 ^ wOf C) rfl trivial ?_
  simp only [St.s5_set_w, if_true, St.set_set, if_neg n3519]
  rw [ia2, ia1, Nat.mod_eq_of_lt a6]
  refine WP.op trivial ?_
  apply hQ
  · simp only [Op.apply, St.s5_set_w, if_true]; ring
  · simp only [Op.apply, St.s5_set_w, if_neg n2419, if_neg n2435]
    exact w24
  · intro j hj
    simp only [not_or] at hj
    obtain ⟨hj19, hj24, hj35, hjS⟩ := hj
    simp only [Op.apply, St.s5_set_w, if_neg hj19, if_neg hj35]
    rw [k2 j (s5_nor hj35 hjS), k1 j (s5_nor hj24 hjS)]
  · simp only [Op.apply, St.s5_set_da]; rw [da2, da1]
  · simp only [Op.apply, St.s5_set_dirty]; rw [d2, d1]
  · simp only [Op.apply, St.s5_set_stk]; rw [sk2, sk1]
  · refine ⟨fun i => ?_, ?_, ?_⟩
    · simp only [Op.apply, St.s5_set_w]
      split_ifs
      · omega
      · omega
      · exact hb2.1 i
    · simp only [Op.apply, St.s5_set_w, if_true]; omega
    · simp only [Op.apply, St.s5_set_da]; exact hb2.2.2
  · omega
instance s5_neZero : NeZero (NC C) := ⟨by unfold NC; positivity⟩
theorem keep_or19 {A B : Wd → Prop} (hA : ∀ j, A j → 19 ≤ j.val) (hB : ∀ j, B j → 19 ≤ j.val) :
    ∀ j, (A j ∨ B j) → 19 ≤ j.val := fun j h => h.elim (hA j) (hB j)
theorem copyNode_wp (pos : Bool) {st : St} (hc : Ctx C xin (wOf C) st)
    (h13 : InLayout C (.out ⟨st.w 20, st.w 21⟩ (st.w 13)))
    (h14 : InLayout C (.out ⟨st.w 20, st.w 21⟩ (st.w 14)))
    (L : List (RName × ZMod (NC C))) (ρ0 : Regs (NC C)) (hD : decode C st.dirty = addAll L ρ0)
    {Q : St → ℕ → Prop}
    (hQ : ∀ st' c, decode C st'.dirty = addAll (L ++ [(.out ⟨st.w 20, st.w 21⟩ (st.w 13),
        sgnOf C pos * decode C st.dirty (.out ⟨st.w 20, st.w 21⟩ (st.w 14)))]) ρ0 →
      RegFrame C st.dirty st'.dirty →
      KeepW (fun j => j = 19 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 35 ∨ IsScr j) st st' →
      st'.ia = st.ia → st'.stk = st.stk → Bnd0 (wOf C) st' → Ctx C xin (wOf C) st' →
      c ≤ 120 * U5 (wOf C) S → Q st' c) :
    WP (C.encode xin) (wOf C) S (copyNode pos) st Q := by
  unfold copyNode; simp only [seqs]
  apply WP.seq
  refine raddr_wp C xin S 30 20 21 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hc h13 (fun s1 c1 v1 k1 ia1 da1 d1 sk1 hb1 hc1 => ?_)
  have p1 : ∀ j : Wd, (j = 30 ∨ j = 19 ∨ j = 35 ∨ IsScr j) → 19 ≤ j.val := by
    rintro j (rfl | rfl | rfl | h) <;> first | decide | exact scr19 h
  have hcx1 := Ctx.upd C xin hc k1 p1 sk1 hb1 (by rw [d1])
  have e20 : s1.w 20 = st.w 20 := k1 20 (by decide)
  have e21 : s1.w 21 = st.w 21 := k1 21 (by decide)
  have e14 : s1.w 14 = st.w 14 := k1 14 (by decide)
  apply WP.seq
  refine raddr_wp C xin S 31 20 21 14 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hcx1 (by rw [e20, e21, e14]; exact h14)
    (fun s2 c2 v2 k2 ia2 da2 d2 sk2 hb2 hc2 => ?_)
  have p2 : ∀ j : Wd, (j = 31 ∨ j = 19 ∨ j = 35 ∨ IsScr j) → 19 ≤ j.val := by
    rintro j (rfl | rfl | rfl | h) <;> first | decide | exact scr19 h
  have hcx2 := Ctx.upd C xin hcx1 k2 p2 sk2 hb2 (by rw [d2])
  rw [e20, e21, e14] at v2
  apply WP.seq
  refine regRead_wp C xin S 32 31 (by decide) (by decide) (by decide) hcx2
    (.out ⟨st.w 20, st.w 21⟩ (st.w 14)) h14 v2 (fun s3 c3 v3 k3 ia3 d3 sk3 hb3 hc3 => ?_)
  have p3 : ∀ j : Wd, (j = 32 ∨ IsScr j) → 19 ≤ j.val := by
    rintro j (rfl | h) <;> first | decide | exact scr19 h
  have hcx3 := Ctx.upd C xin hcx2 k3 p3 sk3 hb3 (by rw [d3])
  have e30 : s3.w 30 = regAddr C (.out ⟨st.w 20, st.w 21⟩ (st.w 13)) := by
    rw [k3 30 (by decide), k2 30 (by decide), v1]; rfl
  have hD3 : decode C s3.dirty = addAll L ρ0 := by rw [d3, d2, d1]; exact hD
  refine regAddS_wp C xin S pos 30 32 (by decide) (by decide) hcx3 _ h13 e30 L ρ0 hD3
    (fun s4 c4 v4 f4 k4 ia4 sk4 hb4 hc4 => ?_)
  have hcx4 := Ctx.upd C xin hcx3 k4 (fun j h => scr19 h) sk4 hb4 f4.1
  apply hQ
  · rw [v4, v3, d2, d1, ZMod.natCast_zmod_val]
  · rw [d3, d2, d1] at f4; exact f4
  · intro j hj
    simp only [not_or] at hj
    obtain ⟨h19, h30, h31, h32, h35, hS⟩ := hj
    rw [k4 j hS, k3 j (s5_nor h32 hS), k2 j (by simp only [not_or]; exact ⟨h31, h19, h35, hS⟩),
      k1 j (by simp only [not_or]; exact ⟨h30, h19, h35, hS⟩)]
  · rw [ia4, ia3, ia2, ia1]
  · rw [sk4, sk3, sk2, sk1]
  · exact hb4
  · exact hcx4
  · omega
end
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace CS494
open CatalyticSorting494.Sorting
theorem forLoop {x : List Bool} {W S : ℕ} {k : Wd} {B : Prog} (M : ℕ) (I : ℕ → St → Prop)
    (cst : ℕ → ℕ)
    (hflag : ∀ j st, I j st → (st.w k % 2 = 1 ↔ j < M))
    (hbody : ∀ j st, j < M → I j st →
      WP x W S B st (fun s c => I (j + 1) s ∧ c + ctlCost ≤ cst j))
    (j : ℕ) {st : St} (hj : j ≤ M) (h0 : I j st) :
    WP x W S (.loop k B) st (fun s c => I M s ∧ c ≤ (∑ t ∈ Finset.Ico j M, cst t) + ctlCost) := by
  suffices H : ∀ n, ∀ j st, M - j = n → j ≤ M → I j st →
      WP x W S (.loop k B) st (fun s c => I M s ∧ c ≤ (∑ t ∈ Finset.Ico j M, cst t) + ctlCost) from
    H _ j st rfl hj h0
  intro n
  induction n with
  | zero =>
    intro j st hn hj h0
    have hjM : j = M := by omega
    subst hjM
    have hb : st.w k % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (st.w k) with h | h
      · exact h
      · exact absurd ((hflag j st h0).1 h) (lt_irrefl _)
    exact ⟨st, ctlCost, Run.loopF hb, h0, by simp⟩
  | succ n ih =>
    intro j st hn hj h0
    have hjM : j < M := by omega
    have hb : st.w k % 2 = 1 := (hflag j st h0).2 hjM
    obtain ⟨s1, c1, hr1, hI1, hc1⟩ := hbody j st hjM h0
    obtain ⟨s2, c2, hr2, hI2, hc2⟩ := ih (j + 1) s1 (by omega) hjM hI1
    refine ⟨s2, c1 + c2 + ctlCost, Run.loopT hb hr1 hr2, hI2, ?_⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot hjM]
    omega
section
variable (C : SymCircuit) (xin : List Bool) (S : ℕ)
structure SF (st0 st : St) : Prop where
  ctx : Ctx C xin (wOf C) st
  lo : ∀ i : Wd, i.val < 19 → st.w i = st0.w i
  stk : st.stk = st0.stk
  rf : RegFrame C st0.dirty st.dirty
variable {C xin}
theorem SF.refl {st0 : St} (h : Ctx C xin (wOf C) st0) : SF C xin st0 st0 :=
  ⟨h, fun _ _ => rfl, rfl, RegFrame.refl C _⟩
theorem SF.next {st0 st st' : St} {P : Wd → Prop} (h : SF C xin st0 st) (hk : KeepW P st st')
    (hP : ∀ j, P j → 19 ≤ j.val) (hs : st'.stk = st.stk) (hb : Bnd0 (wOf C) st')
    (hr : RegFrame C st.dirty st'.dirty) : SF C xin st0 st' where
  ctx := Ctx.upd C xin h.ctx hk hP hs hb hr.1
  lo := fun i hi => (hk i (fun hp => by have := hP i hp; omega)).trans (h.lo i hi)
  stk := hs.trans h.stk
  rf := h.rf.trans hr
theorem RegFrame.of_eq {D D' : List Bool} (h : D' = D) : RegFrame C D D' := by
  rw [h]; exact RegFrame.refl C D
theorem SF.set {st0 st : St} (h : SF C xin st0 st) (d : Wd) (hd : 19 ≤ d.val) (v : ℕ)
    (hv : v < 2 ^ wOf C) : SF C xin st0 (st.set d v) :=
  h.next (KeepW.setK st d v (P := fun j => j = d) rfl) (fun j hj => hj ▸ hd) rfl
    (Bnd0.set' h.ctx.bnd0 d v hv) (RegFrame.of_eq rfl)
theorem SF.setIA {st0 st : St} (h : SF C xin st0 st) (v : ℕ) (hv : v < 2 ^ wOf C) :
    SF C xin st0 { st with ia := v } :=
  h.next (P := fun _ => False) (fun _ _ => rfl) (fun _ h => h.elim) rfl
    ⟨h.ctx.bnd0.1, hv, h.ctx.bnd0.2.2⟩ (RegFrame.of_eq rfl)
theorem SF.w13 {st0 st : St} (h : SF C xin st0 st) : st.w 13 = st0.w 13 := h.lo 13 (by decide)
theorem SF.w14 {st0 st : St} (h : SF C xin st0 st) : st.w 14 = st0.w 14 := h.lo 14 (by decide)
variable (C)
theorem small_lt (v : ℕ) (hv : v ≤ C.wireCount + C.depth + 1) : v < 2 ^ wOf C := by
  have h1 := fw_bound C
  have h2 : 2 ^ C.fieldWidth ≤ 2 ^ wOf C :=
    Nat.pow_le_pow_right (by norm_num) (by unfold wOf; omega)
  omega
theorem cap_lt_pos : 8 * C.fieldWidth * (C.wireCount + C.depth + 2) < 2 ^ wOf C := by
  refine lt_of_le_of_lt ?_ (capacity_lt C)
  unfold capacity; rw [capL_eq]
  have := fw_pos C
  have : 8 * C.fieldWidth * (C.wireCount + C.depth + 2) ≤
      C.fieldWidth * (8 * C.fieldWidth * (C.wireCount + C.depth + 2)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega
theorem outPos_lt (hC : C.WellFormed) : outPos C < 2 ^ wOf C := by
  have := outPos_bound C hC; have := cap_lt_pos C
  omega
noncomputable def cG (ℓ : ℕ) (s : ZMod (NC C)) (ρ : Regs (NC C)) (lam i : ℕ) :
    RName × ZMod (NC C) :=
  (RName.out ⟨lam, i⟩ ℓ, s * ρ (.out ⟨lam, i⟩ (ℓ - 1)))
noncomputable def cpre (ℓ : ℕ) (s : ZMod (NC C)) (ρ : Regs (NC C)) (lam i : ℕ) :
    List (RName × ZMod (NC C)) :=
  (List.range lam).flatMap (fun l => (List.range (C.layerSize l)).map (cG C ℓ s ρ l)) ++
    (List.range i).map (cG C ℓ s ρ lam)
theorem cpre_succ (ℓ : ℕ) (s : ZMod (NC C)) (ρ : Regs (NC C)) (lam i : ℕ) :
    cpre C ℓ s ρ lam (i + 1) = cpre C ℓ s ρ lam i ++ [cG C ℓ s ρ lam i] := by
  simp [cpre, List.range_succ]
theorem cpre_next (ℓ : ℕ) (s : ZMod (NC C)) (ρ : Regs (NC C)) (lam : ℕ) :
    cpre C ℓ s ρ lam (C.layerSize lam) = cpre C ℓ s ρ (lam + 1) 0 := by
  simp [cpre, List.range_succ]
theorem cpre_full (ℓ : ℕ) (s : ZMod (NC C)) (ρ : Regs (NC C)) :
    copyList C (NC C) ℓ s ρ = cpre C ℓ s ρ ℓ 0 := by
  unfold cpre copyList cG; simp
theorem cpre_fst {ℓ : ℕ} {s : ZMod (NC C)} {ρ : Regs (NC C)} {lam i : ℕ}
    {p : RName × ZMod (NC C)} (hp : p ∈ cpre C ℓ s ρ lam i) : ∃ v, p.1 = RName.out v ℓ := by
  simp only [cpre, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨l, _, i', _, rfl⟩ | ⟨i', _, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
open Classical in
theorem addAll_notin {N : ℕ} (L : List (RName × ZMod N)) (ρ : Regs N) (r : RName)
    (h : ∀ p ∈ L, p.1 ≠ r) : addAll L ρ r = ρ r := by
  simp only [addAll]
  rw [s5_sum_map_zero (N := N) L _ (fun p hp => by simp [h p hp])]
  simp
theorem cpre_read {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (s : ZMod (NC C)) (ρ : Regs (NC C)) (lam i : ℕ)
    (v : NodeRef) : addAll (cpre C ℓ s ρ lam i) ρ (.out v (ℓ - 1)) = ρ (.out v (ℓ - 1)) := by
  apply addAll_notin
  intro p hp
  obtain ⟨u, hu⟩ := cpre_fst C hp
  rw [hu]; intro h; injection h with _ h2; omega
theorem inl_out (v : NodeRef) (ℓ : ℕ) (hℓ : ℓ ≤ C.depth) (hl : v.layer ≤ ℓ)
    (hi : v.index < C.layerSize v.layer) : InLayout C (.out v ℓ) :=
  ⟨hℓ, by omega, hi⟩
theorem copyLayer0_wp (pos : Bool) {st0 st : St} (hs : SF C xin st0 st) (hℓ1 : 1 ≤ st0.w 13)
    (hℓd : st0.w 13 ≤ C.depth) (h14 : st0.w 14 + 1 = st0.w 13)
    (hD : decode C st.dirty = decode C st0.dirty) {Q : St → ℕ → Prop}
    (hQ : ∀ s c, SF C xin st0 s → decode C s.dirty =
        addAll (cpre C (st0.w 13) (sgnOf C pos) (decode C st0.dirty) 1 0) (decode C st0.dirty) →
      c ≤ (130 * C.numInputs + 10) * U5 (wOf C) S → Q s c) :
    WP (C.encode xin) (wOf C) S (copyLayer0 pos) st Q := by
  set ℓ := st0.w 13 with hℓ
  set ρ0 := decode C st0.dirty with hρ0
  set sg := sgnOf C pos
  have hU := stepC_le_U (wOf C) S
  have hop := opCost_le_U (wOf C) S
  have hct := ctl_le_U (wOf C) S
  have hn : C.numInputs < 2 ^ wOf C := small_lt C _ (by have := n_le_w C; omega)
  have hb := hs.ctx.bnd0
  have w1 : ∀ s : St, SF C xin st0 s → s.w 1 = C.numInputs := fun s h => h.ctx.w1
  unfold copyLayer0; simp only [seqs]
  refine WP.setThen (d := 20) (v := 0) rfl trivial ?_
  refine WP.setThen (d := 21) (v := 0) rfl trivial ?_
  have s2 := (hs.set 20 (by decide) 0 (by positivity)).set 21 (by decide) 0 (by positivity)
  refine WP.setThen (d := 34) (v := if 0 < C.numInputs then 1 else 0)
    (by simp [Op.apply, hs.ctx.w1]) trivial ?_
  have s3 := s2.set 34 (by decide) (if 0 < C.numInputs then 1 else 0) (by split_ifs <;> omega)
  let I : ℕ → St → Prop := fun j st => SF C xin st0 st ∧ st.w 20 = 0 ∧ st.w 21 = j ∧
    j ≤ C.numInputs ∧ st.w 34 = (if j < C.numInputs then 1 else 0) ∧
    decode C st.dirty = addAll (cpre C ℓ sg ρ0 0 j) ρ0
  have H := forLoop (x := C.encode xin) (W := wOf C) (S := S) (k := 34)
    (B := seqs [copyNode pos, .op (.inc 21), .op (.lt 34 21 1)]) C.numInputs I
    (fun _ => 125 * U5 (wOf C) S) ?flag ?body 0
    (st := ((st.set 20 0).set 21 0).set 34 (if 0 < C.numInputs then 1 else 0)) (Nat.zero_le _) ?init
  case flag =>
    rintro j st ⟨-, -, -, -, h34, -⟩
    rw [h34]; split_ifs with h <;> simp [h]
  case init =>
    refine ⟨s3, by simp, by simp, Nat.zero_le _, by simp, ?_⟩
    simp only [St.s5_set_dirty]; rw [hD]; simp [cpre, addAll_nil]
  case body =>
    rintro j st hj ⟨hsf, h20, h21, hjn, h34, hDj⟩
    simp only [seqs]
    apply WP.seq
    have hi13 : InLayout C (.out ⟨st.w 20, st.w 21⟩ (st.w 13)) := by
      rw [h20, h21, hsf.w13]
      exact inl_out C _ _ hℓd (by simp) (by simp [SymCircuit.layerSize]; omega)
    have hi14 : InLayout C (.out ⟨st.w 20, st.w 21⟩ (st.w 14)) := by
      rw [h20, h21, hsf.w14]
      exact inl_out C _ _ (by omega) (by simp) (by simp [SymCircuit.layerSize]; omega)
    refine copyNode_wp C xin S pos hsf.ctx hi13 hi14 _ ρ0 hDj
      (fun s1 c1 hd1 rf1 k1 ia1 sk1 hb1 hcx1 hc1 => ?_)
    have hsf1 : SF C xin st0 s1 := hsf.next k1
      (by rintro j (rfl | rfl | rfl | rfl | rfl | h) <;> first | decide | exact scr19 h)
      sk1 hb1 rf1
    have e21 : s1.w 21 = j := by rw [k1 21 (by decide), h21]
    refine WP.setThen (d := 21) (v := j + 1)
      (by simp only [Op.apply]; rw [e21, Nat.mod_eq_of_lt (by omega)]) trivial ?_
    have hsf2 := hsf1.set 21 (by decide) (j + 1) (by omega)
    refine WP.setLast (d := 34) (v := if j + 1 < C.numInputs then 1 else 0)
      (by simp [Op.apply, hsf1.ctx.w1]) trivial ?_
    refine ⟨⟨hsf2.set 34 (by decide) _ (by split_ifs <;> omega), ?_, ?_, by omega, ?_, ?_⟩, ?_⟩
    · simp only [St.s5_set_w]; rw [if_neg (by decide), if_neg (by decide), k1 20 (by decide), h20]
    · simp
    · simp
    · simp only [St.s5_set_dirty]
      rw [hd1, cpre_succ, h20, h21, hsf.w13, hsf.w14, hDj, show st0.w 14 = ℓ - 1 by omega,
        cpre_read C hℓ1]
      rfl
    · omega
  refine WP.mono H (fun s c h => hQ s _ h.1.1 ?_ ?_)
  · rw [h.1.2.2.2.2.2, ← cpre_next]; rfl
  · have hc := h.2
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.sub_zero] at hc
    have e1 : (130 * C.numInputs + 10) * U5 (wOf C) S = 130 * (C.numInputs * U5 (wOf C) S) +
      10 * U5 (wOf C) S := by ring
    have e2 : C.numInputs * (125 * U5 (wOf C) S) = 125 * (C.numInputs * U5 (wOf C) S) := by ring
    rw [e1]; rw [e2] at hc; omega
end
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace CS494
open CatalyticSorting494.Sorting
theorem s5_sum_getD_le {α : Type} (f : α → ℕ) (d : α) :
    ∀ (l : List α) (M : ℕ), M ≤ l.length → ∑ i ∈ Finset.range M, f (l.getD i d) ≤ (l.map f).sum
  | [], M, h => by simp at h; subst h; simp
  | a :: t, 0, _ => by simp
  | a :: t, M + 1, h => by
    rw [Finset.sum_range_succ']
    have := s5_sum_getD_le f d t M (by simp at h; omega)
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    omega
theorem WP.iaThen {x : List Bool} {W S : ℕ} {o : Op} {Q : Prog} {st : St} {v : ℕ}
    {R : St → ℕ → Prop} (he : o.apply x W st = { st with ia := v }) (hv : o.Valid S st)
    (k : WP x W S Q { st with ia := v } (fun s2 c2 => R s2 (opCost W S + c2))) :
    WP x W S (.seq (.op o) Q) st R := by
  rw [← he] at k; exact WP.opThen hv k
section
variable (C : SymCircuit) (xin : List Bool) (S : ℕ)
theorem sum_layerSize_le (M : ℕ) (hM : M ≤ C.depth + 1) :
    ∑ lam ∈ Finset.Ico 1 M, C.layerSize lam ≤ C.wireCount := by
  rw [Finset.sum_Ico_eq_sum_range]
  have e : ∀ k, C.layerSize (1 + k) = (C.layers.getD k []).length := by
    intro k; rw [add_comm]; rfl
  simp only [e]
  have h1 := s5_sum_getD_le List.length ([] : List SymGate) C.layers (M - 1)
    (by unfold SymCircuit.depth at hM; omega)
  have h2 : (C.layers.map List.length).sum ≤
      (C.layers.map (fun layer => (layer.map fun g => g.inputs.length + 1).sum)).sum :=
    List.sum_le_sum (fun l _ => len_le_sum l)
  unfold SymCircuit.wireCount
  omega
theorem pos_layer_le (hC : C.WellFormed) (lam : ℕ) (hl : 1 ≤ lam) (hd : lam ≤ C.depth) :
    layerPos C lam + C.fieldWidth ≤ outPos C := by
  rw [← gatePos_zero]
  have := gatePos_mono C lam (Nat.zero_le (C.layerSize lam))
  rw [← layerPos_succ C lam hl hd] at this
  have := layerPos_mono C (show lam + 1 ≤ C.depth + 1 by omega)
  unfold outPos; omega
variable {C xin}
def xOf : Option Bool → Prog
  | some pos => copyNode pos
  | none => skip
theorem walkLayers_eq (cp : Option Bool) : walkLayers cp =
    seqs [.op (.setIA 4), setc 20 1, .op (.lt 34 20 13),
    .loop 34 (seqs [readField 22, .op (.zero 21), .op (.lt 33 21 22),
      .loop 33 (seqs [xOf cp, skipGate, .op (.inc 21), .op (.lt 33 21 22)]),
      .op (.inc 20), .op (.lt 34 20 13)])] := by
  cases cp <;> rfl
theorem walk_wp (cp : Option Bool) (Lf : ℕ → ℕ → List (RName × ZMod (NC C))) (ρ0 : Regs (NC C))
    {st0 st : St}
    (hnext : ∀ lam, Lf lam (C.layerSize lam) = Lf (lam + 1) 0)
    (hX : ∀ st lam i, SF C xin st0 st → 1 ≤ lam → lam < st0.w 13 → i < C.layerSize lam →
      st.w 20 = lam → st.w 21 = i → decode C st.dirty = addAll (Lf lam i) ρ0 →
      WP (C.encode xin) (wOf C) S (xOf cp) st (fun s c => SF C xin st0 s ∧
        decode C s.dirty = addAll (Lf lam (i + 1)) ρ0 ∧ s.ia = st.ia ∧
        KeepW (fun j => j = 19 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 35 ∨ IsScr j) st s ∧
        c ≤ 120 * U5 (wOf C) S))
    (hs : SF C xin st0 st) (hℓ1 : 1 ≤ st0.w 13) (hℓd : st0.w 13 ≤ C.depth)
    (hD : decode C st.dirty = addAll (Lf 1 0) ρ0) {Q : St → ℕ → Prop}
    (hQ : ∀ s c, SF C xin st0 s → s.ia = layerPos C (st0.w 13) →
      decode C s.dirty = addAll (Lf (st0.w 13) 0) ρ0 →
      c ≤ (200 * C.wireCount + 30 * C.depth + 30) * U5 (wOf C) S → Q s c) :
    WP (C.encode xin) (wOf C) S (walkLayers cp) st Q := by
  set ℓ := st0.w 13 with hℓ
  have hC := hs.ctx.wf
  have hx := hs.ctx.xlen
  have hU := stepC_le_U (wOf C) S
  have hop := opCost_le_U (wOf C) S
  have hct := ctl_le_U (wOf C) S
  have hfc := field_cost_le (W := wOf C) (S := S) (L := C.fieldWidth)
    (by unfold wOf; have := fw_pos C; omega)
  have hdW : C.depth + 1 < 2 ^ wOf C := small_lt C _ (by omega)
  have hsz : ∀ lam, C.layerSize lam < 2 ^ wOf C := fun lam =>
    small_lt C _ (by have := layerSize_le_w C lam; omega)
  have hpo := outPos_lt C hC
  rw [walkLayers_eq]; simp only [seqs]
  refine WP.iaThen (v := st.w 4) rfl trivial ?_
  have hs1 := hs.setIA (st.w 4) (hs.ctx.bnd0.1 4)
  have hia1 : st.w 4 = layerPos C 1 := by rw [hs.ctx.w4, layerPos_one]
  refine WP.specThen (setc_spec 20 1 (by omega)) trivial (fun s2 c2 _ hs2 hc2 => ?_)
  subst hs2
  have hs2 := hs1.set 20 (by decide) 1 (by omega)
  refine WP.setThen (d := 34) (v := if 1 < ℓ then 1 else 0)
    (by simp [Op.apply, hs.w13, hℓ]) trivial ?_
  have hs3 := hs2.set 34 (by decide) (if 1 < ℓ then 1 else 0) (by split_ifs <;> omega)
  let OI : ℕ → St → Prop := fun lam st => SF C xin st0 st ∧ st.w 20 = lam ∧ 1 ≤ lam ∧ lam ≤ ℓ ∧
    st.w 34 = (if lam < ℓ then 1 else 0) ∧ st.ia = layerPos C lam ∧
    decode C st.dirty = addAll (Lf lam 0) ρ0
  have H := forLoop (x := C.encode xin) (W := wOf C) (S := S) (k := 34)
    (B := seqs [readField 22, .op (.zero 21), .op (.lt 33 21 22),
      .loop 33 (seqs [xOf cp, skipGate, .op (.inc 21), .op (.lt 33 21 22)]),
      .op (.inc 20), .op (.lt 34 20 13)]) ℓ OI
    (fun lam => 20 * U5 (wOf C) S + 160 * U5 (wOf C) S * C.layerSize lam) ?flag ?body 1
    (st := ((({ st with ia := st.w 4 } : St).set 20 1).set 34 (if 1 < ℓ then 1 else 0)))
    hℓ1 ?init
  case flag =>
    intro j st h
    rw [h.2.2.2.2.1]; split_ifs with h' <;> simp [h']
  case init =>
    refine ⟨hs3, by simp, le_rfl, hℓ1, by simp, by simp [hia1], ?_⟩
    simpa using hD
  case body =>
    rintro lam st hlam ⟨hsf, h20, hl1, hlℓ, h34, hia, hDl⟩
    have hld : lam ≤ C.depth := by omega
    simp only [seqs]
    have hL : st.w LW = C.fieldWidth := by rw [show LW = 0 from rfl, hsf.ctx.w0]
    have hpl := pos_layer_le C hC lam hl1 hld
    refine WP.specThen (readField_spec 22 (by decide) (by decide))
      ⟨hsf.ctx.mac, hsf.ctx.bnd0.1, by rw [hL, hia]; omega⟩
      (fun s1 c1 hr1 ⟨v1, k1, ia1, da1, d1, sk1⟩ hc1 => ?_)
    have hb1 := Bnd0.run (wOf_two_le C) hr1 rfl hsf.ctx.bnd0
    have hsf1 : SF C xin st0 s1 := hsf.next k1
      (by rintro j (rfl | h) <;> first | decide | exact scr19 h) sk1 hb1 (RegFrame.of_eq d1)
    rw [hL, hia, enc_layerSize C xin hC hx lam hl1 hld] at v1
    rw [hL, hia, ← gatePos_zero] at ia1
    rw [hL] at hc1
    refine WP.setThen (d := 21) (v := 0) rfl trivial ?_
    have hsf2 := hsf1.set 21 (by decide) 0 (by omega)
    refine WP.setThen (d := 33) (v := if 0 < C.layerSize lam then 1 else 0)
      (by simp [Op.apply, v1]) trivial ?_
    have hsf3 := hsf2.set 33 (by decide) (if 0 < C.layerSize lam then 1 else 0)
      (by split_ifs <;> omega)
    let II : ℕ → St → Prop := fun i st => SF C xin st0 st ∧ st.w 20 = lam ∧ st.w 21 = i ∧
      i ≤ C.layerSize lam ∧ st.w 22 = C.layerSize lam ∧
      st.w 33 = (if i < C.layerSize lam then 1 else 0) ∧ st.ia = gatePos C lam i ∧
      decode C st.dirty = addAll (Lf lam i) ρ0
    have H2 := forLoop (x := C.encode xin) (W := wOf C) (S := S) (k := 33)
      (B := seqs [xOf cp, skipGate, .op (.inc 21), .op (.lt 33 21 22)]) (C.layerSize lam) II
      (fun _ => 160 * U5 (wOf C) S) ?flag2 ?body2 0
      (st := ((s1.set 21 0).set 33 (if 0 < C.layerSize lam then 1 else 0))) (Nat.zero_le _) ?init2
    case flag2 =>
      intro j st h
      rw [h.2.2.2.2.2.1]; split_ifs with h' <;> simp [h']
    case init2 =>
      refine ⟨hsf3, ?_, by simp, Nat.zero_le _, ?_, by simp, by simp [ia1], ?_⟩
      · simp only [St.s5_set_w]; rw [if_neg (by decide), if_neg (by decide), k1 20 (by decide), h20]
      · simp only [St.s5_set_w]; rw [if_neg (by decide), if_neg (by decide), v1]
      · simp only [St.s5_set_dirty]; rw [d1]; exact hDl
    case body2 =>
      rintro i st hi ⟨hsf, h20', h21, hil, h22, h33, hiai, hDi⟩
      simp only [seqs]
      apply WP.seq
      refine WP.mono (hX st lam i hsf hl1 hlam hi h20' h21 hDi)
        (fun s1 c1 ⟨hsfa, hDa, iaa, ka, hca⟩ => ?_)
      apply WP.seq
      obtain ⟨hg1, -, -⟩ := enc_gate C xin hC hx lam i hl1 hld hi
      have hge := gate_end C hC lam i hl1 hld hi
      unfold gateLen at hge
      refine skipGate_wp C xin S hsfa.ctx (gateAt C ⟨lam, i⟩).inputs.length
        (by rw [iaa, hiai]; exact hg1)
        (by rw [iaa, hiai]; omega) (fun s2 c2 ia2 w24 k2 da2 d2 sk2 hb2 hc2 => ?_)
      have hsfb : SF C xin st0 s2 := hsfa.next k2
        (by rintro j (rfl | rfl | rfl | h) <;> first | decide | exact scr19 h) sk2 hb2
        (RegFrame.of_eq d2)
      have e21 : s2.w 21 = i := by rw [k2 21 (by decide), ka 21 (by decide), h21]
      refine WP.setThen (d := 21) (v := i + 1)
        (by simp only [Op.apply]; rw [e21, Nat.mod_eq_of_lt (by have := hsz lam; omega)])
        trivial ?_
      have hsfc := hsfb.set 21 (by decide) (i + 1) (by have := hsz lam; omega)
      have e22 : s2.w 22 = C.layerSize lam := by
        rw [k2 22 (by decide), ka 22 (by decide), h22]
      refine WP.setLast (d := 33) (v := if i + 1 < C.layerSize lam then 1 else 0)
        (by simp [Op.apply, e22]) trivial ?_
      refine ⟨⟨hsfc.set 33 (by decide) _ (by split_ifs <;> omega), ?_, by simp, by omega, ?_,
        by simp, ?_, ?_⟩, ?_⟩
      · simp only [St.s5_set_w]
        rw [if_neg (by decide), if_neg (by decide), k2 20 (by decide), ka 20 (by decide), h20']
      · simp only [St.s5_set_w]; rw [if_neg (by decide), if_neg (by decide), e22]
      · simp only [St.s5_set_ia]; rw [ia2, iaa, hiai, gatePos_succ C lam i hl1 hi]; unfold gateLen; rfl
      · simp only [St.s5_set_dirty]; rw [d2]; exact hDa
      · omega
    apply WP.seq
    refine WP.mono H2 (fun s4 c4 ⟨⟨hsf4, h20', h21, _, h22, h33, hia4, hD4⟩, hc4⟩ => ?_)
    refine WP.setThen (d := 20) (v := lam + 1)
      (by simp only [Op.apply]; rw [h20', Nat.mod_eq_of_lt (by omega)]) trivial ?_
    have hsf5 := hsf4.set 20 (by decide) (lam + 1) (by omega)
    refine WP.setLast (d := 34) (v := if lam + 1 < ℓ then 1 else 0)
      (by simp [Op.apply, hsf4.w13, hℓ]) trivial ?_
    refine ⟨⟨hsf5.set 34 (by decide) _ (by split_ifs <;> omega), by simp, by omega, by omega,
      by simp, ?_, ?_⟩, ?_⟩
    · simp only [St.s5_set_ia]; rw [hia4, layerPos_succ C lam hl1 hld]
    · simp only [St.s5_set_dirty]; rw [hD4, hnext]
    · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.sub_zero] at hc4
      have e : C.layerSize lam * (160 * U5 (wOf C) S) = 160 * U5 (wOf C) S * C.layerSize lam := by
        ring
      rw [e] at hc4
      omega
  refine WP.mono H (fun s c ⟨⟨hsf, _, _, _, _, hia, hDs⟩, hc⟩ => hQ s _ hsf hia hDs ?_)
  have hsum := sum_layerSize_le C ℓ (by omega)
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, ← Finset.mul_sum] at hc
  have h1 : (ℓ - 1) * (20 * U5 (wOf C) S) ≤ C.depth * (20 * U5 (wOf C) S) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : 160 * U5 (wOf C) S * ∑ i ∈ Finset.Ico 1 ℓ, C.layerSize i ≤
      160 * U5 (wOf C) S * C.wireCount := Nat.mul_le_mul_left _ hsum
  have e : (200 * C.wireCount + 30 * C.depth + 30) * U5 (wOf C) S =
      200 * (C.wireCount * U5 (wOf C) S) + 30 * (C.depth * U5 (wOf C) S) + 30 * U5 (wOf C) S := by
    ring
  have e1 : C.depth * (20 * U5 (wOf C) S) = 20 * (C.depth * U5 (wOf C) S) := by ring
  have e2 : 160 * U5 (wOf C) S * C.wireCount = 160 * (C.wireCount * U5 (wOf C) S) := by ring
  have hc2 : c2 ≤ 3 * U5 (wOf C) S := by
    have : (1 + 2) * stepC (wOf C) S ≤ 3 * U5 (wOf C) S := by omega
    omega
  rw [e]; rw [e1] at h1; rw [e2] at h2
  omega
end
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace CS494
open CatalyticSorting494.Sorting
def PK (j : Wd) : Prop := 19 ≤ j.val ∧ j ≠ 20 ∧ j ≠ 21 ∧ j ≠ 22 ∧ j ≠ 23 ∧ j ≠ 33
instance (j : Wd) : Decidable (PK j) := by unfold PK; infer_instance
theorem PK_scr {j : Wd} (h : IsScr j) : PK j := by
  unfold IsScr at h
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; exact absurd h (by decide))
theorem KeepW.step {P A : Wd → Prop} {a b c : St} (h1 : KeepW P a b) (h2 : KeepW A b c)
    (hA : ∀ j, A j → P j) : KeepW P a c :=
  fun j hj => (h2 j (fun h => hj (hA j h))).trans (h1 j hj)
theorem pow_lt_succ_iff (f j : ℕ) (hj : 1 ≤ j) : 2 ^ j < f + 1 ↔ j < Nat.log 2 f + 1 := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp
    have : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    omega
  · rw [Nat.lt_succ_iff, Nat.lt_succ_iff, Nat.le_log_iff_pow_le (by norm_num) (by omega)]
theorem powLoop_wp {x : List Bool} {W S : ℕ} (f : ℕ) {s : St} (hb : Bnd0 W s)
    (h25 : s.w 25 = 2) (h35 : s.w 35 = f + 1) (h34 : s.w 34 = if 2 < f + 1 then 1 else 0)
    (hf : 2 * f < 2 ^ W) (hW : 2 ≤ 2 ^ W) :
    WP x W S (.loop 34 (seqs [.op (.shl 25 25), .op (.lt 34 25 35)])) s
      (fun s' c => s'.w 25 = modOf f ∧ KeepW (fun j => j = 25 ∨ j = 34) s s' ∧ s'.ia = s.ia ∧
        s'.dirty = s.dirty ∧ s'.stk = s.stk ∧ Bnd0 W s' ∧ c ≤ (3 * f + 1) * U5 W S) := by
  have hop := opCost_le_U W S
  have hct := ctl_le_U W S
  let PI : ℕ → St → Prop := fun j t => t.w 25 = 2 ^ j ∧ 1 ≤ j ∧ t.w 35 = f + 1 ∧
    t.w 34 = (if 2 ^ j < f + 1 then 1 else 0) ∧ KeepW (fun j => j = 25 ∨ j = 34) s t ∧
    t.ia = s.ia ∧ t.dirty = s.dirty ∧ t.stk = s.stk ∧ Bnd0 W t
  have H := forLoop (x := x) (W := W) (S := S) (k := 34)
    (B := seqs [.op (.shl 25 25), .op (.lt 34 25 35)]) (Nat.log 2 f + 1) PI
    (fun _ => 3 * U5 W S) ?flag ?body 1 (st := s) (by omega) ?init
  case flag =>
    intro j t h
    rw [h.2.2.2.1, ← pow_lt_succ_iff f j h.2.1]; split_ifs with h' <;> simp [h']
  case init =>
    exact ⟨by rw [h25]; norm_num, le_rfl, h35, by rw [h34]; norm_num, fun _ _ => rfl, rfl, rfl,
      rfl, hb⟩
  case body =>
    rintro j t hj ⟨t25, hj1, t35, t34, tk, tia, td, tsk, tb⟩
    have hjf : 2 ^ j < f + 1 := (pow_lt_succ_iff f j hj1).2 hj
    have e2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    have hlt : 2 ^ (j + 1) < 2 ^ W := by rw [e2]; omega
    simp only [seqs]
    refine WP.setThen (d := 25) (v := 2 ^ (j + 1))
      (by simp only [Op.apply]; rw [t25, ← e2, Nat.mod_eq_of_lt hlt]) trivial ?_
    refine WP.setLast (d := 34) (v := if 2 ^ (j + 1) < f + 1 then 1 else 0)
      (by simp [Op.apply, t35]) trivial ?_
    have n1 : (35 : Wd) ≠ 34 := by decide
    have n2 : (35 : Wd) ≠ 25 := by decide
    refine ⟨⟨by simp, by omega, by simp only [St.s5_set_w, if_neg n1, if_neg n2]; exact t35,
      by simp, ?_, by simp [tia], by simp [td], by simp [tsk], ?_⟩, ?_⟩
    · intro i hi
      simp only [not_or] at hi
      simp only [St.s5_set_w, if_neg hi.1, if_neg hi.2]
      exact tk i (by simp only [not_or]; exact hi)
    · exact Bnd0.set' (Bnd0.set' tb _ _ hlt) _ _ (by split_ifs <;> omega)
    · omega
  refine WP.mono H (fun s' c ⟨⟨s25, _, _, _, sk, sia, sd, ssk, sb⟩, hc⟩ => ?_)
  refine ⟨by rw [s25]; rfl, sk, sia, sd, ssk, sb, ?_⟩
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.add_sub_cancel] at hc
  have hl := Nat.log_le_self 2 f
  have : Nat.log 2 f * (3 * U5 W S) ≤ f * (3 * U5 W S) := Nat.mul_le_mul_right _ hl
  have e : (3 * f + 1) * U5 W S = f * (3 * U5 W S) + U5 W S := by ring
  rw [e]; omega
theorem take_succ_sum {α : Type} (l : List α) (F : α → ℕ) (d : α) (t : ℕ) (ht : t < l.length) :
    ((l.take (t + 1)).map F).sum = ((l.take t).map F).sum + F (l.getD t d) := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, List.getD_eq_getElem _ _ ht]
  simp only [List.map_append, List.sum_append, Option.toList_some, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
theorem take_sum_le {α : Type} (l : List α) (F : α → ℕ) (N t : ℕ) (hF : ∀ a, F a < N) :
    ((l.take t).map F).sum ≤ t * N := by
  have h := List.sum_le_card_nsmul ((l.take t).map F) N (fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; exact (hF b).le)
  simp only [List.length_map, List.length_take, smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (min_le_left _ _))
section
variable (C : SymCircuit) (xin : List Bool) (S : ℕ)
theorem sq_lt_W (v : ℕ) (hv : v < 2 ^ C.fieldWidth) : v * 2 ^ C.fieldWidth < 2 ^ wOf C := by
  have h1 : v * 2 ^ C.fieldWidth < 2 ^ C.fieldWidth * 2 ^ C.fieldWidth :=
    Nat.mul_lt_mul_of_pos_right hv (by positivity)
  rw [← pow_add] at h1
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by unfold wOf; omega))
variable {C xin}
theorem sumLoop_wp {st0 s : St} (hs : SF C xin st0 s) (ℓ i : ℕ) (hℓ : st0.w 13 = ℓ)
    (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ ≤ C.depth) (h14 : st0.w 14 + 1 = ℓ) (hi : i < C.layerSize ℓ) (m : ℕ)
    (hia : s.ia = gatePos C ℓ i + C.fieldWidth)
    (h24 : s.w 24 = (gateAt C ⟨ℓ, i⟩).inputs.length) (h25 : s.w 25 = m) (h31 : s.w 31 = 0)
    (h26 : s.w 26 = 0)
    (h34 : s.w 34 = if 0 < (gateAt C ⟨ℓ, i⟩).inputs.length then 1 else 0)
    {Q : St → ℕ → Prop}
    (hQ : ∀ t c, SF C xin st0 t → KeepW PK s t → t.w 24 = (gateAt C ⟨ℓ, i⟩).inputs.length →
      t.w 25 = m → t.w 26 = ((gateAt C ⟨ℓ, i⟩).inputs.map
        (fun u => (decode C s.dirty (.out u (ℓ - 1))).val)).sum →
      t.ia = gatePos C ℓ i + C.fieldWidth + 2 * C.fieldWidth * (gateAt C ⟨ℓ, i⟩).inputs.length →
      t.dirty = s.dirty → c ≤ (75 * (gateAt C ⟨ℓ, i⟩).inputs.length + 1) * U5 (wOf C) S →
      Q t c) :
    WP (C.encode xin) (wOf C) S (.loop 34 (seqs [readField 28, readField 29, raddrP 30 28 29 14,
      regRead 32 30, .op (.add 26 26 32), .op (.inc 31), .op (.lt 34 31 24)])) s Q := by
  have hC := hs.ctx.wf
  have hx := hs.ctx.xlen
  set g := gateAt C ⟨ℓ, i⟩ with hg
  set f := g.inputs.length with hf
  set L := C.fieldWidth with hLdef
  set p := gatePos C ℓ i with hp
  set D := s.dirty with hDdef
  let F : NodeRef → ℕ := fun u => (decode C D (.out u (ℓ - 1))).val
  have hU := stepC_le_U (wOf C) S
  have hop := opCost_le_U (wOf C) S
  have hct := ctl_le_U (wOf C) S
  have hfc := field_cost_le (W := wOf C) (S := S) (L := C.fieldWidth)
    (by unfold wOf; have := fw_pos C; omega)
  have hpo := outPos_lt C hC
  have hge : p + (L + 2 * L * f + (f + 1)) ≤ outPos C := by
    have := gate_end C hC ℓ i hℓ1 hℓd hi
    unfold gateLen at this; exact this
  have hfw : f < 2 ^ L := fanin_lt C ℓ i
  have hFl : ∀ u, F u < 2 ^ L := fun u => ZMod.val_lt _
  have henc : ∀ k, k < f → fieldVal (C.encode xin) (p + L + 2 * L * k) L = (g.inputs.getD k ⟨0, 0⟩).layer ∧
      fieldVal (C.encode xin) (p + L + 2 * L * k + L) L = (g.inputs.getD k ⟨0, 0⟩).index :=
    (enc_gate C xin hC hx ℓ i hℓ1 hℓd hi).2.1
  let SI : ℕ → St → Prop := fun j t => SF C xin st0 t ∧ KeepW PK s t ∧ t.w 24 = f ∧ t.w 25 = m ∧
    t.w 31 = j ∧ j ≤ f ∧ t.w 26 = ((g.inputs.take j).map F).sum ∧
    t.w 34 = (if j < f then 1 else 0) ∧ t.ia = p + L + 2 * L * j ∧ t.dirty = D
  have H := forLoop (x := C.encode xin) (W := wOf C) (S := S) (k := 34)
    (B := seqs [readField 28, readField 29, raddrP 30 28 29 14,
      regRead 32 30, .op (.add 26 26 32), .op (.inc 31), .op (.lt 34 31 24)]) f SI
    (fun _ => 75 * U5 (wOf C) S) ?flag ?body 0 (st := s) (Nat.zero_le _) ?init
  case flag =>
    intro j t h
    rw [h.2.2.2.2.2.2.2.1]; split_ifs with h' <;> simp [h']
  case init =>
    exact ⟨hs, fun _ _ => rfl, h24, h25, h31, Nat.zero_le _, by simp [h26], h34, by simp [hia], rfl⟩
  case body =>
    rintro j t hj ⟨tsf, tk, t24, t25, t31, hjf, t26, t34, tia, td⟩
    obtain ⟨e1, e2⟩ := henc j hj
    set u := g.inputs.getD j ⟨0, 0⟩ with hu
    have hmem : u ∈ g.inputs := by rw [hu, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
    have hvr := gate_input_valid C hC ℓ i hℓ1 hℓd hi u hmem
    have hinl : InLayout C (.out ⟨u.layer, u.index⟩ (ℓ - 1)) :=
      inl_out C _ _ (by omega) (by have := hvr.1; simp; omega) hvr.2
    have hm2 : 2 * L * (j + 1) ≤ 2 * L * f := Nat.mul_le_mul_left _ hj
    have hm3 : 2 * L * (j + 1) = 2 * L * j + L + L := by ring
    have hL : ∀ t : St, SF C xin st0 t → t.w LW = L := fun t h => by
      rw [show LW = 0 from rfl, h.ctx.w0]
    simp only [seqs]
    refine WP.specThen (readField_spec 28 (by decide) (by decide))
      ⟨tsf.ctx.mac, tsf.ctx.bnd0.1, by rw [hL t tsf, tia]; omega⟩
      (fun s1 c1 hr1 ⟨v1, k1, ia1, da1, d1, sk1⟩ hc1 => ?_)
    have hb1 := Bnd0.run (wOf_two_le C) hr1 rfl tsf.ctx.bnd0
    have sf1 : SF C xin st0 s1 := tsf.next k1
      (by rintro j (rfl | h) <;> first | decide | exact scr19 h) sk1 hb1 (RegFrame.of_eq d1)
    rw [hL t tsf, tia, e1] at v1; rw [hL t tsf, tia] at ia1; rw [hL t tsf] at hc1
    refine WP.specThen (readField_spec 29 (by decide) (by decide))
      ⟨sf1.ctx.mac, sf1.ctx.bnd0.1, by rw [hL s1 sf1, ia1]; omega⟩
      (fun s2 c2 hr2 ⟨v2, k2, ia2, da2, d2, sk2⟩ hc2 => ?_)
    have hb2 := Bnd0.run (wOf_two_le C) hr2 rfl sf1.ctx.bnd0
    have sf2 : SF C xin st0 s2 := sf1.next k2
      (by rintro j (rfl | h) <;> first | decide | exact scr19 h) sk2 hb2 (RegFrame.of_eq d2)
    rw [hL s1 sf1, ia1, e2] at v2; rw [hL s1 sf1, ia1] at ia2; rw [hL s1 sf1] at hc2
    have w28 : s2.w 28 = u.layer := by rw [k2 28 (by decide), v1]
    have w14 : s2.w 14 = ℓ - 1 := by rw [sf2.w14]; omega
    apply WP.seq
    refine raddr_wp C xin S 30 28 29 14 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) sf2.ctx (by rw [w28, v2, w14]; exact hinl)
      (fun s3 c3 v3 k3 ia3 da3 d3 sk3 hb3 hc3 => ?_)
    have sf3 : SF C xin st0 s3 := sf2.next k3
      (by rintro j (rfl | rfl | rfl | h) <;> first | decide | exact scr19 h) sk3 hb3
      (RegFrame.of_eq d3)
    rw [w28, v2, w14] at v3
    apply WP.seq
    refine regRead_wp C xin S 32 30 (by decide) (by decide) (by decide) sf3.ctx _ hinl v3
      (fun s4 c4 v4 k4 ia4 d4 sk4 hb4 hc4 => ?_)
    have sf4 : SF C xin st0 s4 := sf3.next k4
      (by rintro j (rfl | h) <;> first | decide | exact scr19 h) sk4 hb4 (RegFrame.of_eq d4)
    have hD4 : s3.dirty = D := by rw [d3, d2, d1, td]
    rw [hD4] at v4
    have w26 : s4.w 26 = ((g.inputs.take j).map F).sum := by
      rw [k4 26 (by decide), k3 26 (by decide), k2 26 (by decide), k1 26 (by decide), t26]
    have hsum := take_succ_sum g.inputs F ⟨0, 0⟩ j hj
    have hbnd := take_sum_le g.inputs F (2 ^ L) (j + 1) hFl
    have hbig : (j + 1) * 2 ^ L < 2 ^ wOf C := sq_lt_W C (j + 1) (by rw [← hLdef]; omega)
    refine WP.setThen (d := 26) (v := ((g.inputs.take (j + 1)).map F).sum)
      (by simp only [Op.apply]; rw [w26, v4, hsum, Nat.mod_eq_of_lt (by rw [← hsum]; omega)])
      trivial ?_
    have sf5 := sf4.set 26 (by decide) ((g.inputs.take (j + 1)).map F).sum (by omega)
    have w31 : s4.w 31 = j := by
      rw [k4 31 (by decide), k3 31 (by decide), k2 31 (by decide), k1 31 (by decide), t31]
    have hfW : f < 2 ^ wOf C := small_lt C f (by have : f ≤ C.wireCount := fanin_le_w C ℓ i; omega)
    refine WP.setThen (d := 31) (v := j + 1)
      (by simp only [Op.apply, St.s5_set_w, if_neg (show (31 : Wd) ≠ 26 by decide)]
          rw [w31, Nat.mod_eq_of_lt (by omega)])
      trivial ?_
    have sf6 := sf5.set 31 (by decide) _ (show j + 1 < 2 ^ wOf C by omega)
    have w24 : s4.w 24 = f := by
      rw [k4 24 (by decide), k3 24 (by decide), k2 24 (by decide), k1 24 (by decide), t24]
    refine WP.setLast (d := 34) (v := if j + 1 < f then 1 else 0)
      (by simp [Op.apply, w24]) trivial ?_
    have kk : KeepW PK s s4 :=
      ((((tk.step k1 (by rintro j (rfl | h) <;> first | decide | exact PK_scr h)).step k2
        (by rintro j (rfl | h) <;> first | decide | exact PK_scr h)).step k3
        (by rintro j (rfl | rfl | rfl | h) <;> first | decide | exact PK_scr h)).step k4
        (by rintro j (rfl | h) <;> first | decide | exact PK_scr h))
    refine ⟨⟨sf6.set 34 (by decide) (if j + 1 < f then 1 else 0) (by split_ifs <;> omega), ?_, ?_, ?_, by simp, by omega,
      by simp, by simp, ?_, ?_⟩, ?_⟩
    · exact ((kk.step (KeepW.setK s4 26 _ (P := fun j => j = 26) rfl) (by rintro j rfl; decide)).step
        (KeepW.setK _ 31 _ (P := fun j => j = 31) rfl) (by rintro j rfl; decide)).step
        (KeepW.setK _ 34 _ (P := fun j => j = 34) rfl) (by rintro j rfl; decide)
    · simp only [St.s5_set_w]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), w24]
    · simp only [St.s5_set_w]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide),
        k4 25 (by decide), k3 25 (by decide), k2 25 (by decide), k1 25 (by decide), t25]
    · simp only [St.s5_set_ia]; rw [ia4, ia3, ia2, hm3]; ring
    · simp only [St.s5_set_dirty]; rw [d4, hD4]
    · have hfc' : 10 * (L + 2) * stepC (wOf C) S ≤ 10 * U5 (wOf C) S := hfc
      omega
  refine WP.mono H (fun t c ⟨⟨tsf, tk, t24, t25, _, _, t26, _, tia, td⟩, hc⟩ => ?_)
  refine hQ t c tsf tk t24 t25 ?_ tia td ?_
  · rw [t26, List.take_of_length_le (le_of_eq rfl)]
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.sub_zero] at hc
    have e : (75 * f + 1) * U5 (wOf C) S = f * (75 * U5 (wOf C) S) + U5 (wOf C) S := by ring
    rw [e]; omega
end
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace CS494
open CatalyticSorting494.Sorting
theorem KeepW.stepSet {a b : St} (h : KeepW PK a b) (d : Wd) (v : ℕ) (hd : PK d) :
    KeepW PK a (b.set d v) :=
  h.step (KeepW.setK b d v (P := fun j => j = d) rfl) (by rintro j rfl; exact hd)
section
variable {C : SymCircuit} {xin : List Bool} {S : ℕ}
theorem computeIdx_wp {st0 st : St} (hs : SF C xin st0 st) (ℓ i : ℕ) (hℓ : st0.w 13 = ℓ)
    (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ ≤ C.depth) (h14 : st0.w 14 + 1 = ℓ) (hi : i < C.layerSize ℓ)
    (hia : st.ia = gatePos C ℓ i) {Q : St → ℕ → Prop}
    (hQ : ∀ s c, SF C xin st0 s → KeepW PK st s →
      s.ia = gatePos C ℓ i + C.fieldWidth + 2 * C.fieldWidth * (gateAt C ⟨ℓ, i⟩).inputs.length →
      s.w 24 = (gateAt C ⟨ℓ, i⟩).inputs.length →
      s.w 25 = modOf (gateAt C ⟨ℓ, i⟩).inputs.length →
      s.w 27 = gateIdx (NC C) (decode C st.dirty) (gateAt C ⟨ℓ, i⟩) (ℓ - 1) →
      s.dirty = st.dirty →
      c ≤ (80 * (gateAt C ⟨ℓ, i⟩).inputs.length + 30) * U5 (wOf C) S → Q s c) :
    WP (C.encode xin) (wOf C) S computeIdx st Q := by
  have hC := hs.ctx.wf
  have hx := hs.ctx.xlen
  set g := gateAt C ⟨ℓ, i⟩ with hg
  set f := g.inputs.length with hf
  set L := C.fieldWidth with hLdef
  set p := gatePos C ℓ i with hp
  have hU := stepC_le_U (wOf C) S
  have hop := opCost_le_U (wOf C) S
  have hct := ctl_le_U (wOf C) S
  have hfc : 10 * (L + 2) * stepC (wOf C) S ≤ 10 * U5 (wOf C) S :=
    field_cost_le (W := wOf C) (S := S) (L := C.fieldWidth)
      (by unfold wOf; have := fw_pos C; omega)
  have hpo := outPos_lt C hC
  have hge : p + (L + 2 * L * f + (f + 1)) ≤ outPos C := by
    have := gate_end C hC ℓ i hℓ1 hℓd hi
    unfold gateLen at this; exact this
  have hfW : 2 * f + 2 < 2 ^ wOf C := by
    have h1 : f < 2 ^ L := fanin_lt C ℓ i
    have h2 : 2 ^ (L + 1) < 2 ^ wOf C :=
      Nat.pow_lt_pow_right (by norm_num) (by unfold wOf; have := fw_pos C; omega)
    have h3 : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    omega
  have hg1 : fieldVal (C.encode xin) p L = f := (enc_gate C xin hC hx ℓ i hℓ1 hℓd hi).1
  have hL : st.w LW = L := by rw [show LW = 0 from rfl, hs.ctx.w0]
  unfold computeIdx; simp only [seqs]
  refine WP.specThen (readField_spec 24 (by decide) (by decide))
    ⟨hs.ctx.mac, hs.ctx.bnd0.1, by rw [hL, hia]; omega⟩
    (fun s1 c1 hr1 ⟨v1, k1, ia1, da1, d1, sk1⟩ hc1 => ?_)
  have hb1 := Bnd0.run (wOf_two_le C) hr1 rfl hs.ctx.bnd0
  have sf1 : SF C xin st0 s1 := hs.next k1
    (by rintro j (rfl | h) <;> first | decide | exact scr19 h) sk1 hb1 (RegFrame.of_eq d1)
  rw [hL, hia, hg1] at v1; rw [hL, hia] at ia1; rw [hL] at hc1
  have kk1 : KeepW PK st s1 := k1.mono' (by rintro j (rfl | h) <;> first | decide | exact PK_scr h)
  refine WP.specThen (setc_spec 25 2 (by omega)) trivial (fun s2 c2 _ hs2 hc2 => ?_)
  subst hs2
  refine WP.setThen (d := 35) (v := f) (by simp [Op.apply, v1]) trivial ?_
  refine WP.setThen (d := 35) (v := f + 1)
    (by simp only [Op.apply, St.s5_set_w, if_true]; rw [Nat.mod_eq_of_lt (by omega), St.set_set])
    trivial ?_
  rw [St.set_set]
  refine WP.setThen (d := 34) (v := if 2 < f + 1 then 1 else 0) (by simp [Op.apply]) trivial ?_
  have sf2 := ((sf1.set 25 (by decide) 2 (by omega)).set 35 (by decide) (f + 1) (by omega)).set 34
    (by decide) (if 2 < f + 1 then 1 else 0) (by split_ifs <;> omega)
  have kk2 := ((kk1.stepSet 25 2 (by decide)).stepSet 35 (f + 1) (by decide)).stepSet 34
    (if 2 < f + 1 then 1 else 0) (by decide)
  apply WP.seq
  refine WP.mono (powLoop_wp (x := C.encode xin) (S := S) f sf2.ctx.bnd0 (by simp) (by simp)
    (by simp) (by omega) (wOf_two_le C)) (fun s3 c3 ⟨v3, k3, ia3, d3, sk3, hb3, hc3⟩ => ?_)
  have sf3 : SF C xin st0 s3 := sf2.next k3 (by rintro j (rfl | rfl) <;> decide) sk3 hb3
    (RegFrame.of_eq d3)
  have kk3 := kk2.step k3 (by rintro j (rfl | rfl) <;> decide)
  have w24 : s3.w 24 = f := by rw [k3 24 (by decide)]; simp [v1]
  refine WP.setThen (d := 26) (v := 0) rfl trivial ?_
  refine WP.setThen (d := 31) (v := 0) rfl trivial ?_
  refine WP.setThen (d := 34) (v := if 0 < f then 1 else 0) (by simp [Op.apply, w24]) trivial ?_
  have sf4 := ((sf3.set 26 (by decide) 0 (by omega)).set 31 (by decide) 0 (by omega)).set 34
    (by decide) (if 0 < f then 1 else 0) (by split_ifs <;> omega)
  have kk4 := ((kk3.stepSet 26 0 (by decide)).stepSet 31 0 (by decide)).stepSet 34
    (if 0 < f then 1 else 0) (by decide)
  apply WP.seq
  refine sumLoop_wp (S := S) sf4 ℓ i hℓ hℓ1 hℓd h14 hi (modOf f)
    (by simp [ia3, ia1] <;> rfl) (by simp [w24] <;> rfl) (by simp [v3] <;> rfl)
    (by simp) (by simp) (by simp <;> rfl) (fun s5 c5 sf5 k5 w24' w25 w26 ia5 d5 hc5 => ?_)
  have kk5 := kk4.step k5 (fun j h => h)
  have hm : 2 ≤ modOf f := by
    unfold modOf; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmW : modOf f < 2 ^ wOf C := by
    have := lt_modOf f
    unfold modOf at *
    have h1 : 2 ^ (Nat.log 2 f + 1) ≤ 2 * f + 2 := by
      rcases Nat.eq_zero_or_pos f with h0 | h0
      · rw [h0]; simp
      · have := Nat.pow_log_le_self 2 (show f ≠ 0 by omega)
        rw [pow_succ]; omega
    omega
  refine WP.setThen (d := 35) (v := modOf f) (by simp [Op.apply, w25]) trivial ?_
  refine WP.setThen (d := 35) (v := modOf f - 1)
    (by simp only [Op.apply, St.s5_set_w, if_true]; rw [dec_mod (by omega) hmW, St.set_set])
    trivial ?_
  rw [St.set_set]
  refine WP.setLast (d := 27) (v := (s5.w 26) % modOf f)
    (by simp only [Op.apply, St.s5_set_w, if_true, if_neg (show (26 : Wd) ≠ 35 by decide)]
        unfold modOf; rw [Nat.and_two_pow_sub_one_eq_mod]) trivial ?_
  have hD3 : s3.dirty = st.dirty := by rw [d3]; simp [d1]
  apply hQ
  · exact (sf5.set 35 (by decide) _ (by omega)).set 27 (by decide) _
      (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmW.le)
  · exact (kk5.stepSet 35 _ (by decide)).stepSet 27 _ (by decide)
  · simp only [St.s5_set_ia]; rw [ia5]
  · simp only [St.s5_set_w]; rw [if_neg (by decide), if_neg (by decide), w24']
  · simp only [St.s5_set_w]; rw [if_neg (by decide), if_neg (by decide), w25]
  · simp only [St.s5_set_w, if_true]
    rw [w26]; unfold gateIdx; simp only [St.s5_set_dirty]; rw [hD3]
  · simp only [St.s5_set_dirty]; rw [d5]; simp [hD3]
  · have e : (80 * f + 30) * U5 (wOf C) S = 80 * (f * U5 (wOf C) S) + 30 * U5 (wOf C) S := by ring
    have e3 : (3 * f + 1) * U5 (wOf C) S = 3 * (f * U5 (wOf C) S) + U5 (wOf C) S := by ring
    have e5 : (75 * f + 1) * U5 (wOf C) S = 75 * (f * U5 (wOf C) S) + U5 (wOf C) S := by ring
    have hc2' : c2 ≤ 4 * U5 (wOf C) S := by
      have : (2 + 2) * stepC (wOf C) S ≤ 4 * U5 (wOf C) S := by omega
      omega
    rw [e3] at hc3; rw [e5] at hc5; rw [e]; omega
end
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace CS494
open CatalyticSorting494.Sorting
section
variable {C : SymCircuit} {xin : List Bool} {S : ℕ}
theorem inl_help (hC : C.WellFormed) (ℓ i a : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ ≤ C.depth)
    (hi : i < C.layerSize ℓ) (ha : a < modOf (gateAt C ⟨ℓ, i⟩).inputs.length) :
    InLayout C (.help ℓ i a) :=
  ⟨hℓ1, ⟨by simp; omega, hi⟩, ha⟩
theorem gateIdx_lt (N : ℕ) (ρ : Regs N) (g : SymGate) (ℓ' : ℕ) :
    gateIdx N ρ g ℓ' < modOf g.inputs.length := Nat.mod_lt _ (modOf_pos _)
theorem processIV_wp (pos : Bool) {st0 st : St} (hs : SF C xin st0 st) (ℓ i : ℕ)
    (hℓ : st0.w 13 = ℓ) (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ ≤ C.depth) (h14 : st0.w 14 + 1 = ℓ)
    (hi : i < C.layerSize ℓ) (hia : st.ia = gatePos C ℓ i) (h20 : st.w 20 = ℓ) (h21 : st.w 21 = i)
    (h23 : st.w 23 = gatePos C ℓ i)
    (L : List (RName × ZMod (NC C))) (ρ0 : Regs (NC C)) (hD : decode C st.dirty = addAll L ρ0)
    {Q : St → ℕ → Prop}
    (hQ : ∀ s c, SF C xin st0 s → KeepW PK st s →
      decode C s.dirty = addAll (L ++ [(.out ⟨ℓ, i⟩ ℓ, sgnOf C pos * decode C st.dirty
        (.help ℓ i (gateIdx (NC C) (decode C st.dirty) (gateAt C ⟨ℓ, i⟩) (ℓ - 1))))]) ρ0 →
      c ≤ (80 * (gateAt C ⟨ℓ, i⟩).inputs.length + 130) * U5 (wOf C) S → Q s c) :
    WP (C.encode xin) (wOf C) S (seqs [computeIdx, haddrP 30 23 27, regRead 32 30,
      raddrP 30 20 21 13, regAddS pos 30 32]) st Q := by
  have hC := hs.ctx.wf
  set idx := gateIdx (NC C) (decode C st.dirty) (gateAt C ⟨ℓ, i⟩) (ℓ - 1) with hidx
  have hil : InLayout C (.help ℓ i idx) := inl_help hC ℓ i idx hℓ1 hℓd hi (gateIdx_lt _ _ _ _)
  have hol : InLayout C (.out ⟨ℓ, i⟩ ℓ) := inl_out C _ _ hℓd (by simp) hi
  simp only [seqs]
  apply WP.seq
  refine computeIdx_wp (S := S) hs ℓ i hℓ hℓ1 hℓd h14 hi hia
    (fun s1 c1 sf1 kk1 ia1 w24 w25 w27 d1 hc1 => ?_)
  have e23 : s1.w 23 = gatePos C ℓ i := by rw [kk1 23 (by decide), h23]
  apply WP.seq
  refine haddr_wp C xin S 30 23 27 sf1.ctx (by
      have := regAddr_lt C hC _ hil
      simp only [regAddr, hAddr] at this; rw [e23, w27]; exact this)
    (fun s2 c2 v2 k2 ia2 da2 d2 sk2 hb2 hc2 => ?_)
  have sf2 : SF C xin st0 s2 := sf1.next k2
    (by rintro j (rfl | rfl | rfl | h) <;> first | decide | exact scr19 h) sk2 hb2
    (RegFrame.of_eq d2)
  rw [e23, w27] at v2
  apply WP.seq
  refine regRead_wp C xin S 32 30 (by decide) (by decide) (by decide) sf2.ctx _ hil v2
    (fun s3 c3 v3 k3 ia3 d3 sk3 hb3 hc3 => ?_)
  have sf3 : SF C xin st0 s3 := sf2.next k3
    (by rintro j (rfl | h) <;> first | decide | exact scr19 h) sk3 hb3 (RegFrame.of_eq d3)
  have e20 : s3.w 20 = ℓ := by
    rw [k3 20 (by decide), k2 20 (by decide), kk1 20 (by decide), h20]
  have e21 : s3.w 21 = i := by
    rw [k3 21 (by decide), k2 21 (by decide), kk1 21 (by decide), h21]
  have e13 : s3.w 13 = ℓ := by rw [sf3.w13, hℓ]
  apply WP.seq
  refine raddr_wp C xin S 30 20 21 13 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) sf3.ctx (by rw [e20, e21, e13]; exact hol)
    (fun s4 c4 v4 k4 ia4 da4 d4 sk4 hb4 hc4 => ?_)
  have sf4 : SF C xin st0 s4 := sf3.next k4
    (by rintro j (rfl | rfl | rfl | h) <;> first | decide | exact scr19 h) sk4 hb4
    (RegFrame.of_eq d4)
  rw [e20, e21, e13] at v4
  have hD4 : s4.dirty = st.dirty := by rw [d4, d3, d2, d1]
  refine regAddS_wp C xin S pos 30 32 (by decide) (by decide) sf4.ctx _ hol v4 L ρ0
    (by rw [hD4]; exact hD) (fun s5 c5 v5 f5 k5 ia5 sk5 hb5 hc5 => ?_)
  have sf5 : SF C xin st0 s5 := sf4.next k5 (fun j h => scr19 h) sk5 hb5 f5
  have w32 : s4.w 32 = (decode C st.dirty (.help ℓ i idx)).val := by
    rw [k4 32 (by decide), v3, d2, d1]
  refine hQ s5 _ sf5 ?_ ?_ ?_
  · refine (((kk1.step k2 ?_).step k3 ?_).step k4 ?_).step k5 (fun j h => PK_scr h)
    · rintro j (rfl | rfl | rfl | h) <;> first | decide | exact PK_scr h
    · rintro j (rfl | h) <;> first | decide | exact PK_scr h
    · rintro j (rfl | rfl | rfl | h) <;> first | decide | exact PK_scr h
  · rw [v5, w32, ZMod.natCast_zmod_val]
  · have h1 : 80 * (gateAt C ⟨ℓ, i⟩).inputs.length * U5 (wOf C) S + 30 * U5 (wOf C) S =
        (80 * (gateAt C ⟨ℓ, i⟩).inputs.length + 30) * U5 (wOf C) S := by ring
    have h2 : (80 * (gateAt C ⟨ℓ, i⟩).inputs.length + 130) * U5 (wOf C) S =
        80 * (gateAt C ⟨ℓ, i⟩).inputs.length * U5 (wOf C) S + 130 * U5 (wOf C) S := by ring
    rw [h2]; rw [← h1] at hc1; omega
end
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace CS494
open CatalyticSorting494.Sorting
theorem sub_mod_mod (idx t m W : ℕ) (ht : t ≤ m) (hdvd : m ∣ 2 ^ W) (hm : m ≤ 2 ^ W) :
    ((idx + (2 ^ W - t)) % 2 ^ W) % m = (idx + m - t) % m := by
  rw [Nat.mod_mod_of_dvd _ hdvd]
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hq; have : 0 < 2 ^ W := by positivity
      omega
    · exact h
  have e : idx + (2 ^ W - t) = (idx + m - t) + m * (q - 1) := by
    rw [hq]
    have : m * q = m * (q - 1) + m := by
      rw [Nat.mul_sub, mul_one]; have : m ≤ m * q := Nat.le_mul_of_pos_right _ hq1; omega
    omega
  rw [e, Nat.add_mul_mod_self_left]
open Classical in
theorem addAll_snoc_zero {N : ℕ} (L : List (RName × ZMod N)) (r : RName) (ρ : Regs N) :
    addAll (L ++ [(r, 0)]) ρ = addAll L ρ := by
  funext r'; simp [addAll]
section
variable {C : SymCircuit} {xin : List Bool} {S : ℕ}
theorem modOf_dvd (ℓ i : ℕ) :
    modOf (gateAt C ⟨ℓ, i⟩).inputs.length ∣ 2 ^ wOf C ∧
      modOf (gateAt C ⟨ℓ, i⟩).inputs.length ≤ 2 ^ wOf C := by
  have hf : (gateAt C ⟨ℓ, i⟩).inputs.length < 2 ^ C.fieldWidth := fanin_lt C ℓ i
  have hlog : Nat.log 2 (gateAt C ⟨ℓ, i⟩).inputs.length + 1 ≤ wOf C := by
    rcases Nat.eq_zero_or_pos (gateAt C ⟨ℓ, i⟩).inputs.length with h | h
    · rw [h]; simp; unfold wOf; have := fw_pos C; omega
    · have := Nat.log_lt_of_lt_pow (show (gateAt C ⟨ℓ, i⟩).inputs.length ≠ 0 by omega) hf
      unfold wOf; omega
  exact ⟨pow_dvd_pow 2 hlog, Nat.pow_le_pow_right (by norm_num) hlog⟩
noncomputable def hG (C : SymCircuit) (pos : Bool) (ℓ i idx t : ℕ) : RName × ZMod (NC C) :=
  (RName.help ℓ i ((idx + modOf (gateAt C ⟨ℓ, i⟩).inputs.length - t) %
      modOf (gateAt C ⟨ℓ, i⟩).inputs.length),
    sgnOf C pos * (if (gateAt C ⟨ℓ, i⟩).table.getD t false then 1 else 0))
theorem processIII_wp (pos : Bool) {st0 st : St} (hs : SF C xin st0 st) (ℓ i : ℕ)
    (hℓ : st0.w 13 = ℓ) (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ ≤ C.depth) (h14 : st0.w 14 + 1 = ℓ)
    (hi : i < C.layerSize ℓ) (hia : st.ia = gatePos C ℓ i) (h23 : st.w 23 = gatePos C ℓ i)
    (L : List (RName × ZMod (NC C))) (ρ0 : Regs (NC C)) (hD : decode C st.dirty = addAll L ρ0)
    {Q : St → ℕ → Prop}
    (hQ : ∀ s c, SF C xin st0 s → KeepW PK st s →
      decode C s.dirty = addAll (L ++ (List.range ((gateAt C ⟨ℓ, i⟩).inputs.length + 1)).map
        (hG C pos ℓ i (gateIdx (NC C) (decode C st.dirty) (gateAt C ⟨ℓ, i⟩) (ℓ - 1)))) ρ0 →
      c ≤ (140 * (gateAt C ⟨ℓ, i⟩).inputs.length + 100) * U5 (wOf C) S → Q s c) :
    WP (C.encode xin) (wOf C) S (seqs [computeIdx, .op (.copy 28 24), .op (.inc 28),
      .op (.zero 31), .op (.lt 34 31 28),
      .loop 34 (seqs [.op (.readIn 29),
        .ite 29 (seqs [.op (.sub 32 27 31), .op (.copy 35 25), .op (.dec 35),
          .op (.band 32 32 35), haddrP 30 23 32, regAddS pos 30 oneW]) skip,
        .op .incIA, .op (.inc 31), .op (.lt 34 31 28)])]) st Q := by
  have hC := hs.ctx.wf
  have hx := hs.ctx.xlen
  set g := gateAt C ⟨ℓ, i⟩ with hg
  set f := g.inputs.length with hf
  set m := modOf f with hm
  set idx := gateIdx (NC C) (decode C st.dirty) g (ℓ - 1) with hidx
  set Lw := C.fieldWidth with hLw
  set p := gatePos C ℓ i with hp
  have hU := stepC_le_U (wOf C) S
  have hop := opCost_le_U (wOf C) S
  have hct := ctl_le_U (wOf C) S
  have hpo := outPos_lt C hC
  have hge : p + (Lw + 2 * Lw * f + (f + 1)) ≤ outPos C := by
    have := gate_end C hC ℓ i hℓ1 hℓd hi
    unfold gateLen at this; exact this
  have hidxm : idx < m := gateIdx_lt _ _ _ _
  have hfm : f < m := lt_modOf f
  obtain ⟨hdvd, hmW⟩ := modOf_dvd (C := C) ℓ i
  replace hdvd : m ∣ 2 ^ wOf C := hdvd
  replace hmW : m ≤ 2 ^ wOf C := hmW
  have htab : ∀ t, t ≤ f → (C.encode xin).getD (p + Lw + 2 * Lw * f + t) false =
      g.table.getD t false := (enc_gate C xin hC hx ℓ i hℓ1 hℓd hi).2.2
  simp only [seqs]
  apply WP.seq
  refine computeIdx_wp (S := S) hs ℓ i hℓ hℓ1 hℓd h14 hi hia
    (fun s1 c1 sf1 kk1 ia1 w24 w25 w27 d1 hc1 => ?_)
  replace w24 : s1.w 24 = f := w24
  replace w25 : s1.w 25 = m := w25
  replace w27 : s1.w 27 = idx := w27
  replace ia1 : s1.ia = p + Lw + 2 * Lw * f := ia1
  replace hc1 : c1 ≤ (80 * f + 30) * U5 (wOf C) S := hc1
  refine WP.setThen (d := 28) (v := f) (by simp [Op.apply, w24]) trivial ?_
  refine WP.setThen (d := 28) (v := f + 1)
    (by simp only [Op.apply, St.s5_set_w, if_true]; rw [Nat.mod_eq_of_lt (by omega), St.set_set])
    trivial ?_
  rw [St.set_set]
  refine WP.setThen (d := 31) (v := 0) rfl trivial ?_
  refine WP.setThen (d := 34) (v := 1) (by simp [Op.apply]) trivial ?_
  have sf2 := ((sf1.set 28 (by decide) (f + 1) (by omega)).set 31 (by decide) 0 (by omega)).set 34
    (by decide) 1 (by omega)
  have kk2 := ((kk1.stepSet 28 (f + 1) (by decide)).stepSet 31 0 (by decide)).stepSet 34 1
    (by decide)
  have hD1 : decode C s1.dirty = addAll L ρ0 := by rw [d1]; exact hD
  let TI : ℕ → St → Prop := fun t s => SF C xin st0 s ∧ KeepW PK st s ∧ s.w 31 = t ∧ t ≤ f + 1 ∧
    s.w 28 = f + 1 ∧ s.w 27 = idx ∧ s.w 25 = m ∧ s.w 23 = p ∧
    s.w 34 = (if t < f + 1 then 1 else 0) ∧ s.ia = p + Lw + 2 * Lw * f + t ∧
    decode C s.dirty = addAll (L ++ (List.range t).map (hG C pos ℓ i idx)) ρ0
  have H := forLoop (x := C.encode xin) (W := wOf C) (S := S) (k := 34)
    (B := seqs [.op (.readIn 29),
        .ite 29 (seqs [.op (.sub 32 27 31), .op (.copy 35 25), .op (.dec 35),
          .op (.band 32 32 35), haddrP 30 23 32, regAddS pos 30 oneW]) skip,
        .op .incIA, .op (.inc 31), .op (.lt 34 31 28)]) (f + 1) TI
    (fun _ => 55 * U5 (wOf C) S) ?flag ?body 0
    (st := (((s1.set 28 (f + 1)).set 31 0).set 34 1)) (Nat.zero_le _) ?init
  case flag =>
    intro j t h
    rw [h.2.2.2.2.2.2.2.2.1]; split_ifs with h' <;> simp [h']
  case init =>
    refine ⟨sf2, kk2, by simp, Nat.zero_le _, by simp, ?_, ?_, ?_, by simp, ?_, ?_⟩
    · simp only [St.s5_set_w]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), w27]
    · simp only [St.s5_set_w]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), w25]
    · simp only [St.s5_set_w]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide),
        kk1 23 (by decide), h23]
    · simp [ia1]
    · simp only [St.s5_set_dirty, List.range_zero, List.map_nil, List.append_nil]; exact hD1
  case body =>
    rintro t s ht ⟨tsf, tk, t31, htf, t28, t27, t25, t23, t34, tia, tD⟩
    have hbit := htab t (by omega)
    simp only [seqs]
    refine WP.setThen (d := 29) (v := if g.table.getD t false then 1 else 0)
      (by simp only [Op.apply]; rw [tia, hbit]) trivial ?_
    have sfa := tsf.set 29 (by decide) (if g.table.getD t false then 1 else 0)
      (by split_ifs <;> omega)
    apply WP.wpThen (mid := fun s' c' => SF C xin st0 s' ∧
      KeepW (fun j => j = 19 ∨ j = 30 ∨ j = 32 ∨ j = 35 ∨ IsScr j)
        (s.set 29 (if g.table.getD t false then 1 else 0)) s' ∧
      s'.ia = s.ia ∧
      decode C s'.dirty = addAll (L ++ (List.range (t + 1)).map (hG C pos ℓ i idx)) ρ0 ∧
      c' ≤ 46 * U5 (wOf C) S)
    · rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
      have hGt : hG C pos ℓ i idx t = (RName.help ℓ i ((idx + m - t) % m),
          sgnOf C pos * (if g.table.getD t false then 1 else 0)) := rfl
      rw [hGt]
      generalize hbv : g.table.getD t false = b at sfa ⊢
      cases b
      · refine WP.iteF (by simp) (WP.op trivial ?_)
        simp only [Op.apply, St.set_self]
        refine ⟨sfa, fun _ _ => rfl, by simp, ?_, by omega⟩
        simp only [St.s5_set_dirty, Bool.false_eq_true, if_false, mul_zero]
        rw [tD, addAll_snoc_zero]
      · refine WP.iteT (by simp) ?_
        simp only [if_true] at sfa ⊢
        have hsa27 : (s.set 29 1).w 27 = idx := by simp [t27]
        have hsa31 : (s.set 29 1).w 31 = t := by simp [t31]
        refine WP.setThen (d := 32) (v := (idx + (2 ^ wOf C - t)) % 2 ^ wOf C)
          (by simp only [Op.apply]; rw [hsa27, hsa31]) trivial ?_
        refine WP.setThen (d := 35) (v := m) (by simp [Op.apply, t25]) trivial ?_
        refine WP.setThen (d := 35) (v := m - 1)
          (by simp only [Op.apply, St.s5_set_w, if_true]
              rw [dec_mod (by omega) (by rw [← t25]; exact tsf.ctx.bnd0.1 25), St.set_set])
          trivial ?_
        rw [St.set_set]
        set a := (idx + m - t) % m with ha
        have ham : a < m := Nat.mod_lt _ (by omega)
        have hband : ∀ v, v &&& (m - 1) = v % m := by
          intro v; rw [hm]; unfold modOf; exact Nat.and_two_pow_sub_one_eq_mod v _
        refine WP.setThen (d := 32) (v := a)
          (by simp only [Op.apply, St.s5_set_w, if_true, if_neg (show (32 : Wd) ≠ 35 by decide)]
              rw [hband, sub_mod_mod idx t m _ (by omega) hdvd hmW]) trivial ?_
        have sfc := ((sfa.set 32 (by decide) ((idx + (2 ^ wOf C - t)) % 2 ^ wOf C)
          (Nat.mod_lt _ (by positivity))).set 35 (by decide) (m - 1) (by omega)).set 32
          (by decide) a (by omega)
        have hil : InLayout C (.help ℓ i a) := inl_help hC ℓ i a hℓ1 hℓd hi ham
        have hc23 : ((((s.set 29 1).set 32 ((idx + (2 ^ wOf C - t)) % 2 ^ wOf C)).set 35
            (m - 1)).set 32 a).w 23 = p := by simp [t23]
        have hc32 : ((((s.set 29 1).set 32 ((idx + (2 ^ wOf C - t)) % 2 ^ wOf C)).set 35
            (m - 1)).set 32 a).w 32 = a := by simp
        apply WP.seq
        refine haddr_wp C xin S 30 23 32 sfc.ctx (by
            have := regAddr_lt C hC _ hil
            simp only [regAddr, hAddr] at this; rw [hc23, hc32]; exact this)
          (fun s2 c2 v2 k2 ia2 da2 d2 sk2 hb2 hc2 => ?_)
        have sf2 : SF C xin _ s2 := sfc.next k2
          (by rintro j (rfl | rfl | rfl | h) <;> first | decide | exact scr19 h) sk2 hb2
          (RegFrame.of_eq d2)
        rw [hc23, hc32] at v2
        have hD2 : decode C s2.dirty = addAll (L ++ (List.range t).map (hG C pos ℓ i idx)) ρ0 := by
          rw [d2]; simpa using tD
        refine regAddS_wp C xin S pos 30 oneW (by decide) (by decide) sf2.ctx _ hil v2 _ ρ0 hD2
          (fun s3 c3 v3 f3 k3 ia3 sk3 hb3 hc3 => ?_)
        have sf3 : SF C xin st0 s3 := sf2.next k3 (fun j h => scr19 h) sk3 hb3 f3
        have h1 : s2.w oneW = 1 := sf2.ctx.w12
        refine ⟨sf3, ?_, ?_, ?_, ?_⟩
        · intro j hj
          simp only [not_or] at hj
          obtain ⟨h19, h30, h32, h35, hS⟩ := hj
          rw [k3 j hS, k2 j (by simp only [not_or]; exact ⟨h30, h19, h35, hS⟩)]
          simp [h32, h35]
        · rw [ia3, ia2]; simp
        · rw [v3, h1]; simp
        · omega
    · rintro s' c' ⟨sf', k', ia', D', hc'⟩
      have hia1 : s'.ia + 1 < 2 ^ wOf C := by rw [ia', tia]; omega
      refine WP.iaThen (v := s'.ia + 1) (by simp only [Op.apply]; rw [Nat.mod_eq_of_lt hia1])
        trivial ?_
      have e31 : s'.w 31 = t := by rw [k' 31 (by decide)]; simp [t31]
      have hmlt : m < 2 ^ wOf C := by rw [← t25]; exact tsf.ctx.bnd0.1 25
      have hfW : f + 1 < 2 ^ wOf C := by omega
      refine WP.setThen (d := 31) (v := t + 1)
        (by simp only [Op.apply]; rw [e31, Nat.mod_eq_of_lt (by omega)]) trivial ?_
      have e28 : s'.w 28 = f + 1 := by rw [k' 28 (by decide)]; simp [t28]
      refine WP.setLast (d := 34) (v := if t + 1 < f + 1 then 1 else 0)
        (by simp [Op.apply, e28]) trivial ?_
      have sfz := ((sf'.setIA (s'.ia + 1) hia1).set 31 (by decide) (t + 1) (by omega)).set 34
        (by decide) (if t + 1 < f + 1 then 1 else 0) (by split_ifs <;> omega)
      have kkz : KeepW PK st s' := (tk.stepSet 29 _ (by decide)).step k'
        (by rintro j (rfl | rfl | rfl | rfl | h) <;> first | decide | exact PK_scr h)
      refine ⟨⟨sfz, (kkz.stepSet 31 _ (by decide)).stepSet 34 _ (by decide), by simp, by omega,
        ?_, ?_, ?_, ?_, by simp, ?_, ?_⟩, ?_⟩
      · simp [e28]
      · simp only [St.s5_set_w]; rw [if_neg (by decide), if_neg (by decide)]
        show s'.w 27 = idx
        rw [k' 27 (by decide)]; simp [t27]
      · simp only [St.s5_set_w]; rw [if_neg (by decide), if_neg (by decide)]
        show s'.w 25 = m
        rw [k' 25 (by decide)]; simp [t25]
      · simp only [St.s5_set_w]; rw [if_neg (by decide), if_neg (by decide)]
        show s'.w 23 = p
        rw [k' 23 (by decide)]; simp [t23]
      · simp only [St.s5_set_ia]; rw [ia', tia]; ring
      · simp only [St.s5_set_dirty]; exact D'
      · omega
  refine WP.mono H (fun s c ⟨⟨sf, kk, _, _, _, _, _, _, _, _, hDs⟩, hc⟩ => hQ s _ sf kk hDs ?_)
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.sub_zero] at hc
  have e1 : (140 * f + 100) * U5 (wOf C) S = 140 * (f * U5 (wOf C) S) + 100 * U5 (wOf C) S := by
    ring
  have e2 : (f + 1) * (55 * U5 (wOf C) S) = 55 * (f * U5 (wOf C) S) + 55 * U5 (wOf C) S := by ring
  have e3 : (80 * f + 30) * U5 (wOf C) S = 80 * (f * U5 (wOf C) S) + 30 * U5 (wOf C) S := by ring
  rw [e2] at hc; rw [e3] at hc1; rw [e1]; omega
end
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace CS494
open CatalyticSorting494.Sorting
section
variable {C : SymCircuit} {xin : List Bool} {S : ℕ}
theorem sum_fanin_le (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ ≤ C.depth) :
    ∑ i ∈ Finset.range (C.layerSize ℓ), ((gateAt C ⟨ℓ, i⟩).inputs.length + 1) ≤ C.wireCount := by
  have hsz := layerSize_eq C ℓ hℓ1
  have e : ∀ i, gateAt C ⟨ℓ, i⟩ = (C.layers.getD (ℓ - 1) []).getD i defaultGate := fun i => rfl
  simp only [e]
  have h1 := s5_sum_getD_le (fun g : SymGate => g.inputs.length + 1) defaultGate
    (C.layers.getD (ℓ - 1) []) (C.layerSize ℓ) (le_of_eq hsz)
  have hmem : C.layers.getD (ℓ - 1) [] ∈ C.layers := by
    rw [layer_mem C ℓ hℓ1 hℓd]; exact List.getElem_mem _
  have h2 := layer_sum_le_w C _ hmem
  exact h1.trans h2
theorem gateLoop_wp (k : Kind) (pos : Bool) (Gi : ℕ → List (RName × ZMod (NC C)))
    (L0 : List (RName × ZMod (NC C))) (ρ0 : Regs (NC C)) {st0 st : St} (hs : SF C xin st0 st)
    (ℓ : ℕ) (hℓ : st0.w 13 = ℓ) (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ ≤ C.depth)
    (hia : st.ia = layerPos C ℓ) (hD : decode C st.dirty = addAll L0 ρ0)
    (hP : ∀ s i, SF C xin st0 s → i < C.layerSize ℓ → s.ia = gatePos C ℓ i → s.w 20 = ℓ →
      s.w 21 = i → s.w 23 = gatePos C ℓ i →
      decode C s.dirty = addAll (L0 ++ (List.range i).flatMap Gi) ρ0 →
      WP (C.encode xin) (wOf C) S (processGate k pos) s (fun s' c => SF C xin st0 s' ∧
        KeepW PK s s' ∧ decode C s'.dirty = addAll (L0 ++ (List.range (i + 1)).flatMap Gi) ρ0 ∧
        c ≤ (140 * (gateAt C ⟨ℓ, i⟩).inputs.length + 130) * U5 (wOf C) S))
    {Q : St → ℕ → Prop}
    (hQ : ∀ s c, SF C xin st0 s →
      decode C s.dirty = addAll (L0 ++ (List.range (C.layerSize ℓ)).flatMap Gi) ρ0 →
      c ≤ (200 * C.wireCount + 20) * U5 (wOf C) S → Q s c) :
    WP (C.encode xin) (wOf C) S (gateLoop k pos) st Q := by
  have hC := hs.ctx.wf
  have hx := hs.ctx.xlen
  have hU := stepC_le_U (wOf C) S
  have hop := opCost_le_U (wOf C) S
  have hct := ctl_le_U (wOf C) S
  have hfc := field_cost_le (W := wOf C) (S := S) (L := C.fieldWidth)
    (by unfold wOf; have := fw_pos C; omega)
  have hsz : C.layerSize ℓ < 2 ^ wOf C :=
    small_lt C _ (by have := layerSize_le_w C ℓ; omega)
  have hpo := outPos_lt C hC
  have hℓW : ℓ < 2 ^ wOf C := small_lt C _ (by omega)
  unfold gateLoop; simp only [seqs]
  refine WP.setThen (d := 20) (v := ℓ) (by simp [Op.apply, hs.w13, hℓ]) trivial ?_
  have sf1 := hs.set 20 (by decide) ℓ hℓW
  have hL : (st.set 20 ℓ).w LW = C.fieldWidth := by rw [show LW = 0 from rfl, sf1.ctx.w0]
  have hpl := pos_layer_le C hC ℓ hℓ1 hℓd
  refine WP.specThen (readField_spec 22 (by decide) (by decide))
    ⟨sf1.ctx.mac, sf1.ctx.bnd0.1, by rw [hL]; simp only [St.s5_set_ia]; rw [hia]; omega⟩
    (fun s1 c1 hr1 ⟨v1, k1, ia1, da1, d1, sk1⟩ hc1 => ?_)
  have hb1 := Bnd0.run (wOf_two_le C) hr1 rfl sf1.ctx.bnd0
  have sf2 : SF C xin st0 s1 := sf1.next k1
    (by rintro j (rfl | h) <;> first | decide | exact scr19 h) sk1 hb1 (RegFrame.of_eq d1)
  simp only [St.s5_set_ia] at v1 ia1
  rw [hL, hia, enc_layerSize C xin hC hx ℓ hℓ1 hℓd] at v1
  rw [hL, hia, ← gatePos_zero] at ia1
  rw [hL] at hc1
  refine WP.setThen (d := 21) (v := 0) rfl trivial ?_
  refine WP.setThen (d := 33) (v := if 0 < C.layerSize ℓ then 1 else 0)
    (by simp [Op.apply, v1]) trivial ?_
  have sf3 := (sf2.set 21 (by decide) 0 (by omega)).set 33 (by decide)
    (if 0 < C.layerSize ℓ then 1 else 0) (by split_ifs <;> omega)
  have e20 : s1.w 20 = ℓ := by rw [k1 20 (by decide)]; simp
  let GI : ℕ → St → Prop := fun i s => SF C xin st0 s ∧ s.w 20 = ℓ ∧ s.w 21 = i ∧
    i ≤ C.layerSize ℓ ∧ s.w 22 = C.layerSize ℓ ∧
    s.w 33 = (if i < C.layerSize ℓ then 1 else 0) ∧ s.ia = gatePos C ℓ i ∧
    decode C s.dirty = addAll (L0 ++ (List.range i).flatMap Gi) ρ0
  have H := forLoop (x := C.encode xin) (W := wOf C) (S := S) (k := 33)
    (B := seqs [.op (.getIA 23), processGate k pos, .op (.setIA 23), skipGate,
      .op (.inc 21), .op (.lt 33 21 22)]) (C.layerSize ℓ) GI
    (fun i => 170 * U5 (wOf C) S * ((gateAt C ⟨ℓ, i⟩).inputs.length + 1)) ?flag ?body 0
    (st := ((s1.set 21 0).set 33 (if 0 < C.layerSize ℓ then 1 else 0))) (Nat.zero_le _) ?init
  case flag =>
    intro j t h
    rw [h.2.2.2.2.2.1]; split_ifs with h' <;> simp [h']
  case init =>
    refine ⟨sf3, by simp [e20], by simp, Nat.zero_le _, by simp [v1], by simp, by simp [ia1], ?_⟩
    simp only [St.s5_set_dirty, List.range_zero, List.flatMap_nil, List.append_nil]
    rw [d1]; simpa using hD
  case body =>
    rintro i t hi ⟨tsf, t20, t21, hil, t22, t33, tia, tD⟩
    simp only [seqs]
    refine WP.setThen (d := 23) (v := t.ia) rfl trivial ?_
    have sfa := tsf.set 23 (by decide) t.ia tsf.ctx.bnd0.2.1
    apply WP.seq
    refine WP.mono (hP _ i sfa hi (by simp [tia]) (by simp [t20]) (by simp [t21]) (by simp [tia])
      (by simpa using tD)) (fun s1 c1 ⟨sf1', kk1, D1, hc1'⟩ => ?_)
    have e23 : s1.w 23 = gatePos C ℓ i := by rw [kk1 23 (by decide)]; simp [tia]
    refine WP.iaThen (v := gatePos C ℓ i) (by simp only [Op.apply]; rw [e23]) trivial ?_
    have sfb := sf1'.setIA (gatePos C ℓ i) (by rw [← e23]; exact sf1'.ctx.bnd0.1 23)
    have hld := hℓd
    obtain ⟨hg1, -, -⟩ := enc_gate C xin hC hx ℓ i hℓ1 hℓd hi
    have hge : gatePos C ℓ i + (C.fieldWidth + 2 * C.fieldWidth * (gateAt C ⟨ℓ, i⟩).inputs.length +
        ((gateAt C ⟨ℓ, i⟩).inputs.length + 1)) ≤ outPos C := by
      have := gate_end C hC ℓ i hℓ1 hℓd hi
      unfold gateLen at this; exact this
    apply WP.seq
    refine skipGate_wp C xin S sfb.ctx (gateAt C ⟨ℓ, i⟩).inputs.length hg1 (by simp; omega)
      (fun s2 c2 ia2 w24 k2 da2 d2 sk2 hb2 hc2 => ?_)
    have sfc : SF C xin st0 s2 := sfb.next k2
      (by rintro j (rfl | rfl | rfl | h) <;> first | decide | exact scr19 h) sk2 hb2
      (RegFrame.of_eq d2)
    have e21 : s2.w 21 = i := by
      rw [k2 21 (by decide)]; show s1.w 21 = i; rw [kk1 21 (by decide)]; simp [t21]
    have e22 : s2.w 22 = C.layerSize ℓ := by
      rw [k2 22 (by decide)]; show s1.w 22 = _; rw [kk1 22 (by decide)]; simp [t22]
    have e20' : s2.w 20 = ℓ := by
      rw [k2 20 (by decide)]; show s1.w 20 = _; rw [kk1 20 (by decide)]; simp [t20]
    refine WP.setThen (d := 21) (v := i + 1)
      (by simp only [Op.apply]; rw [e21, Nat.mod_eq_of_lt (by omega)]) trivial ?_
    refine WP.setLast (d := 33) (v := if i + 1 < C.layerSize ℓ then 1 else 0)
      (by simp [Op.apply, e22]) trivial ?_
    refine ⟨⟨(sfc.set 21 (by decide) (i + 1) (by omega)).set 33 (by decide) _
        (by split_ifs <;> omega), by simp [e20'], by simp, by omega, by simp [e22], by simp, ?_, ?_⟩,
      ?_⟩
    · simp only [St.s5_set_ia]; rw [ia2, gatePos_succ C ℓ i hℓ1 hi]; unfold gateLen; simp
    · simp only [St.s5_set_dirty]; rw [d2]; exact D1
    · have e : 170 * U5 (wOf C) S * ((gateAt C ⟨ℓ, i⟩).inputs.length + 1) =
          140 * ((gateAt C ⟨ℓ, i⟩).inputs.length * U5 (wOf C) S) + 130 * U5 (wOf C) S +
          (30 * ((gateAt C ⟨ℓ, i⟩).inputs.length * U5 (wOf C) S) + 40 * U5 (wOf C) S) := by ring
      have e' : (140 * (gateAt C ⟨ℓ, i⟩).inputs.length + 130) * U5 (wOf C) S =
          140 * ((gateAt C ⟨ℓ, i⟩).inputs.length * U5 (wOf C) S) + 130 * U5 (wOf C) S := by ring
      rw [e', ← Nat.zero_add (140 * _)] at hc1'
      rw [e]; omega
  refine WP.mono H (fun s c ⟨⟨sf, _, _, _, _, _, _, hDs⟩, hc⟩ => hQ s _ sf hDs ?_)
  have hsum := sum_fanin_le (C := C) ℓ hℓ1 hℓd
  rw [← Finset.range_eq_Ico, ← Finset.mul_sum] at hc
  have h2 : 170 * U5 (wOf C) S * ∑ i ∈ Finset.range (C.layerSize ℓ),
      ((gateAt C ⟨ℓ, i⟩).inputs.length + 1) ≤ 170 * U5 (wOf C) S * C.wireCount :=
    Nat.mul_le_mul_left _ hsum
  have e1 : (200 * C.wireCount + 20) * U5 (wOf C) S =
      200 * (C.wireCount * U5 (wOf C) S) + 20 * U5 (wOf C) S := by ring
  have e2 : 170 * U5 (wOf C) S * C.wireCount = 170 * (C.wireCount * U5 (wOf C) S) := by ring
  rw [e2] at h2; rw [e1]; omega
end
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace CS494
open CatalyticSorting494.Sorting
theorem s5_gateIdx_congr {N : ℕ} (ρ ρ' : Regs N) (g : SymGate) (ℓ' : ℕ)
    (h : ∀ u, ρ (.out u ℓ') = ρ' (.out u ℓ')) : gateIdx N ρ g ℓ' = gateIdx N ρ' g ℓ' := by
  unfold gateIdx; simp only [h]
theorem flatMap_range_succ {α : Type} (G : ℕ → List α) (i : ℕ) :
    (List.range (i + 1)).flatMap G = (List.range i).flatMap G ++ G i := by
  simp [List.range_succ]
section
variable {C : SymCircuit} {xin : List Bool} {S : ℕ}
theorem walk_some (pos : Bool) {st0 st : St} (hs : SF C xin st0 st) (hℓ1 : 1 ≤ st0.w 13)
    (hℓd : st0.w 13 ≤ C.depth) (h14 : st0.w 14 + 1 = st0.w 13)
    (hD : decode C st.dirty = addAll (cpre C (st0.w 13) (sgnOf C pos) (decode C st0.dirty) 1 0)
      (decode C st0.dirty)) {Q : St → ℕ → Prop}
    (hQ : ∀ s c, SF C xin st0 s → s.ia = layerPos C (st0.w 13) →
      decode C s.dirty = addAll (cpre C (st0.w 13) (sgnOf C pos) (decode C st0.dirty)
        (st0.w 13) 0) (decode C st0.dirty) →
      c ≤ (200 * C.wireCount + 30 * C.depth + 30) * U5 (wOf C) S → Q s c) :
    WP (C.encode xin) (wOf C) S (walkLayers (some pos)) st Q := by
  set ℓ := st0.w 13 with hℓ
  set ρ0 := decode C st0.dirty
  refine walk_wp (S := S) (some pos) (cpre C ℓ (sgnOf C pos) ρ0) ρ0 (cpre_next C _ _ _) ?_ hs hℓ1
    hℓd hD hQ
  intro t lam i tsf hl1 hlℓ hi h20 h21 tD
  have hi13 : InLayout C (.out ⟨t.w 20, t.w 21⟩ (t.w 13)) := by
    rw [h20, h21, tsf.w13]; exact inl_out C _ _ hℓd (by simp; omega) hi
  have hi14 : InLayout C (.out ⟨t.w 20, t.w 21⟩ (t.w 14)) := by
    rw [h20, h21, tsf.w14]; exact inl_out C _ _ (by omega) (by simp; omega) hi
  refine copyNode_wp C xin S pos tsf.ctx hi13 hi14 _ ρ0 tD
    (fun s1 c1 hd1 rf1 k1 ia1 sk1 hb1 hcx1 hc1 => ⟨tsf.next k1
      (by rintro j (rfl | rfl | rfl | rfl | rfl | h) <;> first | decide | exact scr19 h)
      sk1 hb1 rf1, ?_, ia1, k1, hc1⟩)
  rw [hd1, cpre_succ, h20, h21, tsf.w13, tsf.w14, tD, show st0.w 14 = ℓ - 1 by omega,
    cpre_read C hℓ1]
  rfl
theorem walk_none {st0 st : St} (hs : SF C xin st0 st) (hℓ1 : 1 ≤ st0.w 13)
    (hℓd : st0.w 13 ≤ C.depth) {Q : St → ℕ → Prop}
    (hQ : ∀ s c, SF C xin st0 s → s.ia = layerPos C (st0.w 13) →
      decode C s.dirty = decode C st.dirty →
      c ≤ (200 * C.wireCount + 30 * C.depth + 30) * U5 (wOf C) S → Q s c) :
    WP (C.encode xin) (wOf C) S (walkLayers none) st Q := by
  refine walk_wp (S := S) none (fun _ _ => []) (decode C st.dirty) (fun _ => rfl) ?_ hs hℓ1
    hℓd (by simp [addAll_nil]) (fun s c h1 h2 h3 h4 => hQ s c h1 h2 (by simpa [addAll_nil] using h3) h4)
  intro t lam i tsf hl1 hlℓ hi h20 h21 tD
  refine WP.op trivial ?_
  rw [show (Op.copy 47 47).apply (C.encode xin) (wOf C) t = t from St.set_self t 47]
  have hU := opCost_le_U (wOf C) S
  exact ⟨tsf, by simpa using tD, rfl, fun _ _ => rfl, by omega⟩
noncomputable def gG (C : SymCircuit) (pos : Bool) (ℓ : ℕ) (ρ0 : Regs (NC C)) (i : ℕ) :
    List (RName × ZMod (NC C)) :=
  [(RName.out ⟨ℓ, i⟩ ℓ, sgnOf C pos *
    ρ0 (.help ℓ i (gateIdx (NC C) ρ0 (gateAt C ⟨ℓ, i⟩) (ℓ - 1))))]
theorem gateListIV_eq (pos : Bool) (ℓ : ℕ) (ρ0 : Regs (NC C)) :
    gateListIV C (NC C) ℓ (sgnOf C pos) ρ0 = (List.range (C.layerSize ℓ)).flatMap (gG C pos ℓ ρ0) := by
  unfold gateListIV gG
  induction (C.layerSize ℓ) with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih]
noncomputable def hGs (C : SymCircuit) (pos : Bool) (ℓ : ℕ) (ρ0 : Regs (NC C)) (i : ℕ) :
    List (RName × ZMod (NC C)) :=
  (List.range ((gateAt C ⟨ℓ, i⟩).inputs.length + 1)).map
    (hG C pos ℓ i (gateIdx (NC C) ρ0 (gateAt C ⟨ℓ, i⟩) (ℓ - 1)))
theorem helpList_eq (pos : Bool) (ℓ : ℕ) (ρ0 : Regs (NC C)) :
    helpList C (NC C) ℓ (sgnOf C pos) ρ0 = (List.range (C.layerSize ℓ)).flatMap (hGs C pos ℓ ρ0) :=
  rfl
theorem gate_IV (k : Kind) (hk : k ≠ .III) (pos : Bool) (L0 : List (RName × ZMod (NC C)))
    (ρ0 : Regs (NC C)) {st0 st : St} (hs : SF C xin st0 st) (ℓ : ℕ) (hℓ : st0.w 13 = ℓ)
    (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ ≤ C.depth) (h14 : st0.w 14 + 1 = ℓ)
    (hL0 : ∀ p ∈ L0, ∃ v, p.1 = RName.out v ℓ)
    (hia : st.ia = layerPos C ℓ) (hD : decode C st.dirty = addAll L0 ρ0) {Q : St → ℕ → Prop}
    (hQ : ∀ s c, SF C xin st0 s →
      decode C s.dirty = addAll (L0 ++ gateListIV C (NC C) ℓ (sgnOf C pos) ρ0) ρ0 →
      c ≤ (200 * C.wireCount + 20) * U5 (wOf C) S → Q s c) :
    WP (C.encode xin) (wOf C) S (gateLoop k pos) st Q := by
  rw [gateListIV_eq] at hQ
  refine gateLoop_wp (S := S) k pos (gG C pos ℓ ρ0) L0 ρ0 hs ℓ hℓ hℓ1 hℓd hia hD ?_ hQ
  intro s i sf hi sia s20 s21 s23 sD
  have hpg : processGate k pos = seqs [computeIdx, haddrP 30 23 27, regRead 32 30,
      raddrP 30 20 21 13, regAddS pos 30 32] := by
    cases k
    · rfl
    · exact absurd rfl hk
    · rfl
  rw [hpg]
  have hent : ∀ p ∈ L0 ++ (List.range i).flatMap (gG C pos ℓ ρ0), ∃ v, p.1 = RName.out v ℓ := by
    intro p hp
    rcases List.mem_append.1 hp with h | h
    · exact hL0 p h
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
      simp only [gG, List.mem_singleton] at hj; rw [hj]; exact ⟨_, rfl⟩
  have hread : ∀ r, (∀ v, r ≠ RName.out v ℓ) → decode C s.dirty r = ρ0 r := by
    intro r hr; rw [sD]; apply addAll_notin; intro p hp
    obtain ⟨v, hv⟩ := hent p hp; rw [hv]; exact fun h => hr v h.symm
  have hidx : gateIdx (NC C) (decode C s.dirty) (gateAt C ⟨ℓ, i⟩) (ℓ - 1) =
      gateIdx (NC C) ρ0 (gateAt C ⟨ℓ, i⟩) (ℓ - 1) :=
    s5_gateIdx_congr _ _ _ _ (fun u => hread _ (fun v h => by injection h with _ h2; omega))
  refine processIV_wp (S := S) pos sf ℓ i hℓ hℓ1 hℓd h14 hi sia s20 s21 s23 _ ρ0 sD
    (fun s' c sf' kk D' hc => ⟨sf', kk, ?_, ?_⟩)
  · rw [D', hidx, hread _ (fun v h => by injection h), flatMap_range_succ, List.append_assoc]
    rfl
  · have e1 : (80 * (gateAt C ⟨ℓ, i⟩).inputs.length + 130) * U5 (wOf C) S ≤
        (140 * (gateAt C ⟨ℓ, i⟩).inputs.length + 130) * U5 (wOf C) S :=
      Nat.mul_le_mul_right _ (by omega)
    omega
theorem gate_III (pos : Bool) (L0 : List (RName × ZMod (NC C)))
    (ρ0 : Regs (NC C)) {st0 st : St} (hs : SF C xin st0 st) (ℓ : ℕ) (hℓ : st0.w 13 = ℓ)
    (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ ≤ C.depth) (h14 : st0.w 14 + 1 = ℓ)
    (hL0 : ∀ p ∈ L0, ∃ v, p.1 = RName.out v ℓ)
    (hia : st.ia = layerPos C ℓ) (hD : decode C st.dirty = addAll L0 ρ0) {Q : St → ℕ → Prop}
    (hQ : ∀ s c, SF C xin st0 s →
      decode C s.dirty = addAll (L0 ++ helpList C (NC C) ℓ (sgnOf C pos) ρ0) ρ0 →
      c ≤ (200 * C.wireCount + 20) * U5 (wOf C) S → Q s c) :
    WP (C.encode xin) (wOf C) S (gateLoop .III pos) st Q := by
  rw [helpList_eq] at hQ
  refine gateLoop_wp (S := S) .III pos (hGs C pos ℓ ρ0) L0 ρ0 hs ℓ hℓ hℓ1 hℓd hia hD ?_ hQ
  intro s i sf hi sia s20 s21 s23 sD
  have hent : ∀ p ∈ L0 ++ (List.range i).flatMap (hGs C pos ℓ ρ0), ∀ u, p.1 ≠ RName.out u (ℓ - 1) := by
    intro p hp u
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨v, hv⟩ := hL0 p h; rw [hv]; intro e; injection e with _ e2; omega
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hj
      simp [hG]
  have hidx : gateIdx (NC C) (decode C s.dirty) (gateAt C ⟨ℓ, i⟩) (ℓ - 1) =
      gateIdx (NC C) ρ0 (gateAt C ⟨ℓ, i⟩) (ℓ - 1) := by
    apply s5_gateIdx_congr; intro u; rw [sD]; apply addAll_notin; intro p hp; exact hent p hp u
  refine processIII_wp (S := S) pos sf ℓ i hℓ hℓ1 hℓd h14 hi sia s23 _ ρ0 sD
    (fun s' c sf' kk D' hc => ⟨sf', kk, ?_, ?_⟩)
  · rw [D', hidx, flatMap_range_succ, List.append_assoc]
    rfl
  · have e1 : (140 * (gateAt C ⟨ℓ, i⟩).inputs.length + 100) * U5 (wOf C) S ≤
        (140 * (gateAt C ⟨ℓ, i⟩).inputs.length + 130) * U5 (wOf C) S :=
      Nat.mul_le_mul_right _ (by omega)
    omega
end
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace CS494
open CatalyticSorting494.Sorting
theorem sub_mod_eq (a b W : ℕ) (hb : b ≤ a) (ha : a < 2 ^ W) (hbW : b ≤ 2 ^ W) :
    (a + (2 ^ W - b)) % 2 ^ W = a - b := by
  rw [show a + (2 ^ W - b) = (a - b) + 2 ^ W by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
section
variable {C : SymCircuit} {xin : List Bool} {S : ℕ}
theorem stepIn_wp (pos : Bool) {st : St} (hc : Ctx C xin (wOf C) st) {Q : St → ℕ → Prop}
    (hQ : ∀ s c, SF C xin st s →
      decode C s.dirty = addAll (inList C (NC C) xin (sgnOf C pos)) (decode C st.dirty) →
      c ≤ (70 * C.numInputs + 3) * U5 (wOf C) S → Q s c) :
    WP (C.encode xin) (wOf C) S (stepInProg pos) st Q := by
  have hC := hc.wf
  have hx := hc.xlen
  have hs := SF.refl hc
  set ρ0 := decode C st.dirty
  set sg := sgnOf C pos
  have hU := stepC_le_U (wOf C) S
  have hop := opCost_le_U (wOf C) S
  have hct := ctl_le_U (wOf C) S
  have hn : C.numInputs < 2 ^ wOf C := small_lt C _ (by have := n_le_w C; omega)
  have hpo := outPos_lt C hC
  have hl1 : 4 * C.fieldWidth + 1 + C.numInputs ≤ outPos C := by
    rw [← layerPos_one]; unfold outPos; exact layerPos_mono C (by omega)
  unfold stepInProg; simp only [seqs]
  refine WP.setThen (d := 21) (v := 0) rfl trivial ?_
  refine WP.setThen (d := 34) (v := if 0 < C.numInputs then 1 else 0)
    (by simp [Op.apply, hc.w1]) trivial ?_
  have s2 := (hs.set 21 (by decide) 0 (by omega)).set 34 (by decide)
    (if 0 < C.numInputs then 1 else 0) (by split_ifs <;> omega)
  let IN : ℕ → St → Prop := fun j s => SF C xin st s ∧ s.w 21 = j ∧ j ≤ C.numInputs ∧
    s.w 34 = (if j < C.numInputs then 1 else 0) ∧
    decode C s.dirty = addAll ((List.range j).map (fun i =>
      (RName.out ⟨0, i⟩ 0, sg * (if xin.getD i false then 1 else 0)))) ρ0
  have H := forLoop (x := C.encode xin) (W := wOf C) (S := S) (k := 34)
    (B := seqs [.op (.zero 20), raddrP 30 20 21 20, .op (.sub 35 4 1), .op (.add 35 35 21),
      .op (.setIA 35), .op (.readIn 32), regAddS pos 30 32, .op (.inc 21), .op (.lt 34 21 1)])
    C.numInputs IN (fun _ => 70 * U5 (wOf C) S) ?flag ?body 0
    (st := ((st.set 21 0).set 34 (if 0 < C.numInputs then 1 else 0))) (Nat.zero_le _) ?init
  case flag =>
    intro j t h
    rw [h.2.2.2.1]; split_ifs with h' <;> simp [h']
  case init =>
    exact ⟨s2, by simp, Nat.zero_le _, by simp,
      by simp only [St.s5_set_dirty, List.range_zero, List.map_nil, addAll_nil]; rfl⟩
  case body =>
    rintro j t hj ⟨tsf, t21, hjn, t34, tD⟩
    simp only [seqs]
    refine WP.setThen (d := 20) (v := 0) rfl trivial ?_
    have sfa := tsf.set 20 (by decide) 0 (by omega)
    have hin : InLayout C (.out ⟨0, j⟩ 0) :=
      inl_out C _ _ (Nat.zero_le _) le_rfl (by simp [SymCircuit.layerSize]; omega)
    apply WP.seq
    refine raddr_wp C xin S 30 20 21 20 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) sfa.ctx (by simp [t21]; exact hin)
      (fun s1 c1 v1 k1 ia1 da1 d1 sk1 hb1 hc1 => ?_)
    have sf1 : SF C xin st s1 := sfa.next k1
      (by rintro j (rfl | rfl | rfl | h) <;> first | decide | exact scr19 h) sk1 hb1
      (RegFrame.of_eq d1)
    have e4 : s1.w 4 = 4 * C.fieldWidth + 1 + C.numInputs := by
      rw [sf1.lo 4 (by decide)]; exact hc.w4
    have e1 : s1.w 1 = C.numInputs := by rw [sf1.lo 1 (by decide)]; exact hc.w1
    refine WP.setThen (d := 35) (v := 4 * C.fieldWidth + 1)
      (by simp only [Op.apply]; rw [e4, e1, sub_mod_eq _ _ _ (by omega) (by omega) (by omega)]
          congr 1; omega) trivial ?_
    have e21 : s1.w 21 = j := by rw [k1 21 (by decide)]; simp [t21]
    refine WP.setThen (d := 35) (v := 4 * C.fieldWidth + 1 + j)
      (by simp only [Op.apply, St.s5_set_w, if_true, if_neg (show (21 : Wd) ≠ 35 by decide)]
          rw [e21, Nat.mod_eq_of_lt (by omega), St.set_set]) trivial ?_
    rw [St.set_set]
    refine WP.iaThen (v := 4 * C.fieldWidth + 1 + j) (by simp [Op.apply]) trivial ?_
    have hbit : (C.encode xin).getD (4 * C.fieldWidth + 1 + j) false = xin.getD j false :=
      enc_input C xin hx j hj
    refine WP.setThen (d := 32) (v := if xin.getD j false then 1 else 0)
      (by simp only [Op.apply]; rw [hbit]) trivial ?_
    have sfb := ((sf1.set 35 (by decide) (4 * C.fieldWidth + 1 + j) (by omega)).setIA
      (4 * C.fieldWidth + 1 + j) (by omega)).set 32 (by decide)
      (if xin.getD j false then 1 else 0) (by split_ifs <;> omega)
    have h30 : ((({ (s1.set 35 (4 * C.fieldWidth + 1 + j)) with
        ia := 4 * C.fieldWidth + 1 + j } : St)).set 32 (if xin.getD j false then 1 else 0)).w 30 =
        regAddr C (.out ⟨0, j⟩ 0) := by
      simp only [St.s5_set_w, if_neg (show (30 : Wd) ≠ 32 by decide)]
      show (s1.set 35 (4 * C.fieldWidth + 1 + j)).w 30 = _
      simp only [St.s5_set_w, if_neg (show (30 : Wd) ≠ 35 by decide)]
      rw [v1]; simp [t21]; rfl
    apply WP.seq
    refine regAddS_wp C xin S pos 30 32 (by decide) (by decide) sfb.ctx _ hin h30 _ ρ0
      (by show decode C s1.dirty = _; rw [d1]; exact tD) (fun s2 c2 v2 f2 k2 ia2 sk2 hb2 hc2 => ?_)
    have sf2 : SF C xin st s2 := sfb.next k2 (fun j h => scr19 h) sk2 hb2 f2
    have e21' : s2.w 21 = j := by rw [k2 21 (by decide)]; simp [e21]
    refine WP.setThen (d := 21) (v := j + 1)
      (by simp only [Op.apply]; rw [e21', Nat.mod_eq_of_lt (by omega)]) trivial ?_
    refine WP.setLast (d := 34) (v := if j + 1 < C.numInputs then 1 else 0)
      (by simp [Op.apply, sf2.ctx.w1]) trivial ?_
    refine ⟨⟨(sf2.set 21 (by decide) (j + 1) (by omega)).set 34 (by decide) _
      (by split_ifs <;> omega), by simp, by omega, by simp, ?_⟩, by omega⟩
    simp only [St.s5_set_dirty]
    rw [v2, List.range_succ, List.map_append, List.map_singleton]
    congr 3
    simp <;> rfl
  refine WP.mono H (fun s c ⟨⟨sf, _, _, _, hDs⟩, hc⟩ => hQ s _ sf hDs ?_)
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.sub_zero] at hc
  have e1 : (70 * C.numInputs + 3) * U5 (wOf C) S =
      70 * (C.numInputs * U5 (wOf C) S) + 3 * U5 (wOf C) S := by ring
  have e2 : C.numInputs * (70 * U5 (wOf C) S) = 70 * (C.numInputs * U5 (wOf C) S) := by ring
  rw [e2] at hc; rw [e1]; omega
end
end CS494
end

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
variable (C : SymCircuit) (xin : List Bool) (S : ℕ)
def StepPost (C : SymCircuit) (xin : List Bool) (f : Regs (NC C) → Regs (NC C)) (st st' : St) :
    Prop :=
  decode C st'.dirty = f (decode C st.dirty) ∧ RegFrame C st.dirty st'.dirty ∧
    Ctx C xin (wOf C) st' ∧ KeepW (fun i => 19 ≤ i.val) st st' ∧ st'.stk = st.stk
theorem stepProg_spec (k : Kind) (pos : Bool) :
    Spec (C.encode xin) (wOf C) S (stepProg k pos)
      (fun st => Ctx C xin (wOf C) st ∧ 1 ≤ st.w 13 ∧ st.w 13 ≤ C.depth ∧ st.w 14 + 1 = st.w 13)
      (fun st st' => StepPost C xin (stepFn C k pos (st.w 13)) st st')
      (fun _ => stepBound C (wOf C) S) := by
  intro st ⟨hc, h1, h2, h3⟩
  set ℓ := st.w 13 with hℓ
  set ρ0 := decode C st.dirty with hρ0
  have hs := SF.refl hc
  have hn := n_le_w C
  have eB : stepBound C (wOf C) S = 2000 * ((C.wireCount + C.depth + 1) * U5 (wOf C) S) := by
    unfold stepBound U5; ring
  have fin : ∀ s c, SF C xin st s → decode C s.dirty = stepFn C k pos ℓ ρ0 →
      c ≤ 2000 * ((C.wireCount + C.depth + 1) * U5 (wOf C) S) →
      StepPost C xin (stepFn C k pos ℓ) st s ∧ c ≤ stepBound C (wOf C) S :=
    fun s c sf hD hcost => ⟨⟨hD, sf.rf, sf.ctx, fun i hi => sf.lo i (by omega), sf.stk⟩,
      by rw [eB]; exact hcost⟩
  have hL0 : ∀ p ∈ cpre C ℓ (sgnOf C pos) ρ0 ℓ 0, ∃ v, p.1 = RName.out v ℓ :=
    fun p hp => cpre_fst C hp
  have ecost : (C.wireCount + C.depth + 1) * U5 (wOf C) S =
      C.wireCount * U5 (wOf C) S + C.depth * U5 (wOf C) S + U5 (wOf C) S := by ring
  have hnU : C.numInputs * U5 (wOf C) S ≤ C.wireCount * U5 (wOf C) S :=
    Nat.mul_le_mul_right _ hn
  suffices H : WP (C.encode xin) (wOf C) S (stepProg k pos) st (fun s c =>
      StepPost C xin (stepFn C k pos ℓ) st s ∧ c ≤ stepBound C (wOf C) S) by
    obtain ⟨s, c, hr, hp, hcost⟩ := H; exact ⟨s, c, hr, hp, hcost⟩
  cases k with
  | I =>
    show WP _ _ _ (seqs [copyLayer0 pos, walkLayers (some pos), gateLoop .I pos]) _ _
    simp only [seqs]
    apply WP.seq
    refine copyLayer0_wp (C := C) (S := S) pos hs h1 h2 h3 rfl (fun s1 c1 sf1 D1 hc1 => ?_)
    apply WP.seq
    refine walk_some (S := S) pos sf1 h1 h2 h3 D1 (fun s2 c2 sf2 ia2 D2 hc2 => ?_)
    refine gate_IV (S := S) .I (by decide) pos _ ρ0 sf2 ℓ rfl h1 h2 h3 hL0 ia2 D2
      (fun s3 c3 sf3 D3 hc3 => fin s3 _ sf3 ?_ ?_)
    · rw [D3, ← cpre_full]; exact (stepI_eq_addAll C (NC C) ℓ (sgnOf C pos) ρ0).symm
    · have e1 : (130 * C.numInputs + 10) * U5 (wOf C) S =
          130 * (C.numInputs * U5 (wOf C) S) + 10 * U5 (wOf C) S := by ring
      have e2 : (200 * C.wireCount + 30 * C.depth + 30) * U5 (wOf C) S =
          200 * (C.wireCount * U5 (wOf C) S) + 30 * (C.depth * U5 (wOf C) S) +
            30 * U5 (wOf C) S := by ring
      have e3 : (200 * C.wireCount + 20) * U5 (wOf C) S =
          200 * (C.wireCount * U5 (wOf C) S) + 20 * U5 (wOf C) S := by ring
      rw [e1] at hc1; rw [e2] at hc2; rw [e3] at hc3; rw [ecost]; omega
  | III =>
    show WP _ _ _ (seqs [copyLayer0 pos, walkLayers (some pos), gateLoop .III pos]) _ _
    simp only [seqs]
    apply WP.seq
    refine copyLayer0_wp (C := C) (S := S) pos hs h1 h2 h3 rfl (fun s1 c1 sf1 D1 hc1 => ?_)
    apply WP.seq
    refine walk_some (S := S) pos sf1 h1 h2 h3 D1 (fun s2 c2 sf2 ia2 D2 hc2 => ?_)
    refine gate_III (S := S) pos _ ρ0 sf2 ℓ rfl h1 h2 h3 hL0 ia2 D2
      (fun s3 c3 sf3 D3 hc3 => fin s3 _ sf3 ?_ ?_)
    · rw [D3, ← cpre_full]; exact (stepIII_eq_addAll C (NC C) ℓ (sgnOf C pos) ρ0).symm
    · have e1 : (130 * C.numInputs + 10) * U5 (wOf C) S =
          130 * (C.numInputs * U5 (wOf C) S) + 10 * U5 (wOf C) S := by ring
      have e2 : (200 * C.wireCount + 30 * C.depth + 30) * U5 (wOf C) S =
          200 * (C.wireCount * U5 (wOf C) S) + 30 * (C.depth * U5 (wOf C) S) +
            30 * U5 (wOf C) S := by ring
      have e3 : (200 * C.wireCount + 20) * U5 (wOf C) S =
          200 * (C.wireCount * U5 (wOf C) S) + 20 * U5 (wOf C) S := by ring
      rw [e1] at hc1; rw [e2] at hc2; rw [e3] at hc3; rw [ecost]; omega
  | V =>
    show WP _ _ _ (seqs [walkLayers none, gateLoop .V pos]) _ _
    simp only [seqs]
    apply WP.seq
    refine walk_none (S := S) hs h1 h2 (fun s2 c2 sf2 ia2 D2 hc2 => ?_)
    refine gate_IV (S := S) .V (by decide) pos [] ρ0 sf2 ℓ rfl h1 h2 h3 (by simp) ia2
      (by rw [D2, addAll_nil]) (fun s3 c3 sf3 D3 hc3 => fin s3 _ sf3 ?_ ?_)
    · rw [D3, List.nil_append]; exact (stepV_eq_addAll C (NC C) ℓ (sgnOf C pos) ρ0).symm
    · have e2 : (200 * C.wireCount + 30 * C.depth + 30) * U5 (wOf C) S =
          200 * (C.wireCount * U5 (wOf C) S) + 30 * (C.depth * U5 (wOf C) S) +
            30 * U5 (wOf C) S := by ring
      have e3 : (200 * C.wireCount + 20) * U5 (wOf C) S =
          200 * (C.wireCount * U5 (wOf C) S) + 20 * U5 (wOf C) S := by ring
      rw [e2] at hc2; rw [e3] at hc3; rw [ecost]; omega
theorem stepInProg_spec (pos : Bool) :
    Spec (C.encode xin) (wOf C) S (stepInProg pos)
      (fun st => Ctx C xin (wOf C) st)
      (fun st st' => StepPost C xin (stepIn C (NC C) xin (sgnOf C pos)) st st')
      (fun _ => stepBound C (wOf C) S) := by
  intro st hc
  have hn := n_le_w C
  have eB : stepBound C (wOf C) S = 2000 * ((C.wireCount + C.depth + 1) * U5 (wOf C) S) := by
    unfold stepBound U5; ring
  have hnU : C.numInputs * U5 (wOf C) S ≤ C.wireCount * U5 (wOf C) S :=
    Nat.mul_le_mul_right _ hn
  obtain ⟨s, c, hr, sf, hD, hcost⟩ := stepIn_wp (S := S) pos hc (Q := fun s c => SF C xin st s ∧
    decode C s.dirty = addAll (inList C (NC C) xin (sgnOf C pos)) (decode C st.dirty) ∧
    c ≤ (70 * C.numInputs + 3) * U5 (wOf C) S) (fun s c h1 h2 h3 => ⟨h1, h2, h3⟩)
  refine ⟨s, c, hr, ⟨?_, sf.rf, sf.ctx, fun i hi => sf.lo i (by omega), sf.stk⟩, ?_⟩
  · rw [hD]; exact (stepIn_eq_addAll C (NC C) xin (sgnOf C pos) _).symm
  · show c ≤ stepBound C (wOf C) S
    rw [eB]
    have e1 : (70 * C.numInputs + 3) * U5 (wOf C) S =
        70 * (C.numInputs * U5 (wOf C) S) + 3 * U5 (wOf C) S := by ring
    have e2 : (C.wireCount + C.depth + 1) * U5 (wOf C) S =
        C.wireCount * U5 (wOf C) S + C.depth * U5 (wOf C) S + U5 (wOf C) S := by ring
    rw [e1] at hcost; rw [e2]; omega
end CS494
end


