-- Prove2me | Definitions.hex_2d.hex_cc.Def_CMatch_EN
-- name    : CMatch_EN
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:45:07.571261+00:00
-- url     : https://prove2.me/theorems/2dcc6a9e-e30c-517e-ace1-951c5546eafa
-- title:
--   Catalytic matching: catalytic Berkowitz coefficient engine
-- statement:
--   A catalytic engine that adds $\pm\mathrm{coeff}_k\,\mathrm{charpolyRev}(M) \bmod 2^K$ to a catalyst field, for an integer matrix $M$ given by an entry oracle, restoring all other catalyst bits; plus the lowest-set-bit reader used for zero tests and $2$-adic valuations. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_66.hex_3f.Def_CMatch_IF

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
theorem Exec.inv {P : Prog NR} {s s' : St NR} {t : ℕ} (h : Exec x w P s s' t) :
    RegOK w s → s.ih ≤ x.length + 1 → s.ch ≤ s.cat.length →
    RegOK w s' ∧ s'.ih ≤ x.length + 1 ∧ s'.ch ≤ s'.cat.length ∧ s'.cat.length = s.cat.length := by
  induction h with
  | skip => intro a b c; exact ⟨a, b, c, rfl⟩
  | op o s =>
    intro hR hi hc
    have hp : (2:ℕ) ^ w > 0 := by positivity
    have upd : ∀ (r : Reg) (v : ℕ), v < 2 ^ w → RegOK w { s with reg := Function.update s.reg r v } := by
      intro r v hv q; simp only [Function.update]; split_ifs with hq
      · subst hq; exact hv
      · exact hR q
    cases o with
    | inc r => exact ⟨upd _ _ (Nat.mod_lt _ hp), hi, hc, rfl⟩
    | dec r => exact ⟨upd _ _ (lt_of_le_of_lt (Nat.sub_le _ _) (hR _)), hi, hc, rfl⟩
    | clr r => exact ⟨upd _ _ hp, hi, hc, rfl⟩
    | mov r t => exact ⟨upd _ _ (hR _), hi, hc, rfl⟩
    | add r t => exact ⟨upd _ _ (Nat.mod_lt _ hp), hi, hc, rfl⟩
    | sub r t => exact ⟨upd _ _ (lt_of_le_of_lt (Nat.sub_le _ _) (hR _)), hi, hc, rfl⟩
    | shl r => exact ⟨upd _ _ (Nat.mod_lt _ hp), hi, hc, rfl⟩
    | shr r => exact ⟨upd _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (hR _)), hi, hc, rfl⟩
    | inL => exact ⟨hR, by simp only [Op.sem]; omega, hc, rfl⟩
    | inR => exact ⟨hR, by simp only [Op.sem]; split_ifs <;> omega, hc, rfl⟩
    | catL => exact ⟨hR, hi, by simp only [Op.sem]; omega, rfl⟩
    | catR => exact ⟨hR, hi, by simp only [Op.sem]; split_ifs <;> omega, rfl⟩
    | catW b => exact ⟨hR, hi, by simp [Op.sem, hc], by simp [Op.sem]⟩
    | emit b => exact ⟨hR, hi, hc, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    intro a b c
    obtain ⟨a1, b1, c1, d1⟩ := ih₁ a b c
    obtain ⟨a2, b2, c2, d2⟩ := ih₂ a1 b1 c1
    exact ⟨a2, b2, c2, d2.trans d1⟩
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | loopF _ => intro a b c; exact ⟨a, b, c, rfl⟩
  | loopT _ _ _ ih₁ ih₂ =>
    intro a b c
    obtain ⟨a1, b1, c1, d1⟩ := ih₁ a b c
    obtain ⟨a2, b2, c2, d2⟩ := ih₂ a1 b1 c1
    exact ⟨a2, b2, c2, d2.trans d1⟩
theorem Terminates.withInv {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w P s Q B) (hR : RegOK w s) (hH : HeadsOK x s) :
    Terminates x w P s (fun s' => Q s' ∧ RegOK w s' ∧ HeadsOK x s' ∧
      s'.cat.length = s.cat.length) B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  obtain ⟨a, b, c, d⟩ := Exec.inv he hR hH.1 hH.2
  exact ⟨s', t, he, ⟨hq, a, ⟨b, c⟩, d⟩, ht⟩
theorem forUpE {i n : Reg} {body : Prog NR} (I : ℕ → St NR → Prop) (N B : ℕ)
    (hN : N < 2 ^ w) (hin : i ≠ n)
    (hbody : ∀ k s, k < N → I k s → s.reg i = k → s.reg n = N →
      Terminates x w body s (fun s' => I (k + 1) (setReg s' i (k + 1)) ∧ s'.reg i = k ∧
        s'.reg n = N) B) :
    ∀ s, I 0 s → s.reg i = 0 → s.reg n = N →
      Terminates x w (forUp i n body) s (fun s' => I N s' ∧ s'.reg i = N ∧ s'.reg n = N)
        ((N + 1) * (B + 2)) := by
  intro s hI hi hn
  have key := Terminates.loop (x := x) (w := w) (c := .lt i n) (p := .seq body (.op (.inc i)))
    (fun s => ∃ k, k ≤ N ∧ I k s ∧ s.reg i = k ∧ s.reg n = N) (fun s => N - s.reg i) (B + 1)
    (by
      rintro s ⟨k, hk, hIk, hik, hnk⟩ hc
      simp only [Cond.eval, decide_eq_true_eq] at hc
      have hkN : k < N := by omega
      have h1 := hbody k s hkN hIk hik hnk
      refine (Terminates.seq h1 (fun s' hs' => Terminates.op ?_ le_rfl)).mono (fun s' h => h) le_rfl
      obtain ⟨hI', hi', hn'⟩ := hs'
      have he : Op.sem x w (.inc i) s' = setReg s' i (k + 1) := by
        simp [Op.sem, hi', Nat.mod_eq_of_lt (show k + 1 < 2 ^ w by omega)]
      rw [he]
      refine ⟨⟨k + 1, by omega, hI', ?_, ?_⟩, ?_⟩
      · simp [setReg]
      · simp [setReg, Function.update_of_ne hin.symm, hn']
      · simp [setReg]; omega)
    s ⟨0, Nat.zero_le _, hI, hi, hn⟩
  refine key.mono ?_ ?_
  · rintro s' ⟨⟨k, hk, hIk, hik, hnk⟩, hc⟩
    simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at hc
    have : k = N := by omega
    subst this
    exact ⟨hIk, hik, hnk⟩
  · simp [hi]
@[simp] theorem rg_val {k : ℕ} (h : k < NR) : (rg k).val = k := Nat.mod_eq_of_lt h
theorem rg_ne {a b : ℕ} (ha : a < NR) (hb : b < NR) (h : a ≠ b) : rg a ≠ rg b := by
  intro e; apply h; have := congrArg Fin.val e; simpa [rg_val ha, rg_val hb] using this
@[simp] theorem setReg_reg (s : St NR) (r : Reg) (v : ℕ) (q : Reg) :
    (setReg s r v).reg q = if q = r then v else s.reg q := by
  simp [setReg, Function.update]
@[simp] theorem setReg_cat (s : St NR) (r : Reg) (v : ℕ) : (setReg s r v).cat = s.cat := rfl
@[simp] theorem setReg_out (s : St NR) (r : Reg) (v : ℕ) : (setReg s r v).out = s.out := rfl
@[simp] theorem setReg_ih (s : St NR) (r : Reg) (v : ℕ) : (setReg s r v).ih = s.ih := rfl
@[simp] theorem setReg_ch (s : St NR) (r : Reg) (v : ℕ) : (setReg s r v).ch = s.ch := rfl
theorem Terminates.seq' {P Q : Prog NR} {s : St NR} {M F : St NR → Prop} {B₁ B₂ B : ℕ}
    (h₁ : Terminates x w P s M B₁) (h₂ : ∀ s', M s' → Terminates x w Q s' F B₂)
    (hB : B₁ + B₂ ≤ B) : Terminates x w (.seq P Q) s F B :=
  (Terminates.seq h₁ h₂).mono (fun _ h => h) hB
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl Finset
def setFields (cat : List Bool) (eb K nf : ℕ) (g : ℕ → ZMod (2 ^ K)) : List Bool :=
  cat.mapIdx (fun j b => if eb ≤ j ∧ j < eb + nf * K then (g ((j - eb) / K)).val.testBit ((j - eb) % K) else b)
@[simp] theorem setFields_length (cat : List Bool) (eb K nf : ℕ) (g : ℕ → ZMod (2 ^ K)) :
    (setFields cat eb K nf g).length = cat.length := by simp [setFields]
theorem getD_eq_getElem' {C : List Bool} {q : ℕ} (hq : q < C.length) : C.getD q false = C[q] := by
  simp [List.getD_eq_getElem?_getD, hq]
theorem getD_setFields (cat : List Bool) (eb K nf : ℕ) (g : ℕ → ZMod (2 ^ K)) (j : ℕ) :
    (setFields cat eb K nf g).getD j false =
      if eb ≤ j ∧ j < eb + nf * K ∧ j < cat.length then (g ((j - eb) / K)).val.testBit ((j - eb) % K)
      else cat.getD j false := by
  by_cases hj : j < cat.length
  · rw [getD_eq_getElem' (by simpa using hj), getD_eq_getElem' hj]
    simp only [setFields, List.getElem_mapIdx]
    split_ifs <;> tauto
  · have h1 : (setFields cat eb K nf g).getD j false = false := by
      simp [List.getD_eq_getElem?_getD, show cat.length ≤ j by omega]
    have h2 : cat.getD j false = false := by
      simp [List.getD_eq_getElem?_getD, show cat.length ≤ j by omega]
    rw [h1, if_neg (by omega), h2]
theorem getD_setFields_out (cat : List Bool) (eb K nf : ℕ) (g : ℕ → ZMod (2 ^ K)) (j : ℕ)
    (hj : j < eb ∨ eb + nf * K ≤ j) : (setFields cat eb K nf g).getD j false = cat.getD j false := by
  rw [getD_setFields, if_neg (by omega)]
def bv (b : Bool) : ℕ := if b then 1 else 0
theorem sum_bits_eq_mod (n K : ℕ) : ∑ t ∈ range K, bv (n.testBit t) * 2 ^ t = n % 2 ^ K := by
  induction K with
  | zero => simp [Nat.mod_one]
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    have : n / 2 ^ K % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : n / 2 ^ K % 2 = 0 ∨ n / 2 ^ K % 2 = 1) with h | h <;> simp [bv, h]
theorem bitsVal_eq_sum (cat : List Bool) (a K : ℕ) :
    bitsVal cat a K = ∑ t ∈ range K, bv (cat.getD (a + t) false) * 2 ^ t := by
  unfold bitsVal; refine sum_congr rfl fun t _ => ?_; cases cat.getD (a + t) false <;> simp [bv]
theorem bitsVal_lt (cat : List Bool) (a K : ℕ) : bitsVal cat a K < 2 ^ K := by
  induction K with
  | zero => simp [bitsVal]
  | succ K ih =>
    rw [bitsVal_eq_sum, sum_range_succ, ← bitsVal_eq_sum, pow_succ]
    have : bv (cat.getD (a + K) false) ≤ 1 := by cases cat.getD (a + K) false <;> simp [bv]
    have : bv (cat.getD (a + K) false) * 2 ^ K ≤ 2 ^ K := by nlinarith
    omega
theorem bitsVal_succ' (cat : List Bool) (a L : ℕ) :
    bitsVal cat a (L + 1) = bv (cat.getD a false) + 2 * bitsVal cat (a + 1) L := by
  rw [bitsVal_eq_sum, bitsVal_eq_sum, sum_range_succ', mul_sum]
  simp only [pow_succ, pow_zero, mul_one, add_zero]
  rw [add_comm]; congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [show a + (t + 1) = a + 1 + t by omega]; ring
theorem testBit_bitsVal (cat : List Bool) (a L t : ℕ) (ht : t < L) :
    (bitsVal cat a L).testBit t = cat.getD (a + t) false := by
  induction t generalizing a L with
  | zero =>
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [bitsVal_succ', Nat.testBit_zero]
    cases h : cat.getD a false <;> simp [bv]
  | succ t ih =>
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [bitsVal_succ', Nat.testBit_succ]
    have : (bv (cat.getD a false) + 2 * bitsVal cat (a + 1) L) / 2 = bitsVal cat (a + 1) L := by
      have : bv (cat.getD a false) ≤ 1 := by cases cat.getD a false <;> simp [bv]
      omega
    rw [this, ih (a + 1) L (by omega)]
    congr 1; omega
theorem div_mod_field {eb K f i : ℕ} (hi : i < K) :
    (eb + f * K + i - eb) / K = f ∧ (eb + f * K + i - eb) % K = i := by
  have hK : 0 < K := by omega
  rw [show eb + f * K + i - eb = i + K * f by ring_nf; omega]
  constructor
  · rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hi, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
theorem bitsVal_setFields (cat : List Bool) (eb K nf : ℕ) (g : ℕ → ZMod (2 ^ K)) {f : ℕ}
    (hf : f < nf) (hlen : eb + nf * K ≤ cat.length) :
    bitsVal (setFields cat eb K nf g) (eb + f * K) K = (g f).val := by
  rw [bitsVal_eq_sum]
  have : ∀ t ∈ range K, bv ((setFields cat eb K nf g).getD (eb + f * K + t) false) * 2 ^ t =
      bv ((g f).val.testBit t) * 2 ^ t := by
    intro t ht
    have ht := mem_range.mp ht
    rw [getD_setFields, if_pos]
    · obtain ⟨h1, h2⟩ := div_mod_field (eb := eb) (f := f) ht; rw [h1, h2]
    · have : (f + 1) * K ≤ nf * K := Nat.mul_le_mul_right _ hf
      refine ⟨by omega, ?_, ?_⟩ <;> nlinarith
  rw [sum_congr rfl this, sum_bits_eq_mod, Nat.mod_eq_of_lt (ZMod.val_lt _)]
theorem bitsSet_setFields (cat : List Bool) (eb K nf : ℕ) (g : ℕ → ZMod (2 ^ K)) {f : ℕ}
    (hf : f < nf) (v : ℕ) :
    bitsSet (setFields cat eb K nf g) (eb + f * K) K v =
      setFields cat eb K nf (Function.update g f (v : ZMod (2 ^ K))) := by
  have hfK : (f + 1) * K ≤ nf * K := Nat.mul_le_mul_right _ hf
  apply List.ext_getElem
  · simp [bitsSet]
  · intro j h1 h2
    simp only [bitsSet, setFields, List.getElem_mapIdx]
    by_cases hin : eb + f * K ≤ j ∧ j < eb + f * K + K
    · rw [if_pos hin, if_pos ⟨by omega, by nlinarith⟩]
      obtain ⟨i, hi, rfl⟩ : ∃ i, i < K ∧ j = eb + f * K + i := ⟨j - (eb + f * K), by omega, by omega⟩
      obtain ⟨e1, e2⟩ := div_mod_field (eb := eb) (f := f) hi
      rw [e1, e2, Function.update_self, ZMod.val_natCast, Nat.testBit_mod_two_pow]
      simp [hi, show eb + f * K + i - (eb + f * K) = i by omega]
    · rw [if_neg hin]
      split_ifs with hr
      · congr 2
        rw [Function.update_of_ne]
        intro he
        have hK : 0 < K := by
          rcases Nat.eq_zero_or_pos K with h | h
          · subst h; simp at hin hr; omega
          · exact h
        have h3 := Nat.div_add_mod (j - eb) K
        rw [he, mul_comm] at h3
        have := Nat.mod_lt (j - eb) hK
        apply hin; constructor <;> omega
      · rfl
theorem setFields_self (cat : List Bool) (eb K nf : ℕ) (hlen : eb + nf * K ≤ cat.length) :
    setFields cat eb K nf (fun f => ((bitsVal cat (eb + f * K) K : ℕ) : ZMod (2 ^ K))) = cat := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [setFields, List.getElem_mapIdx]
    split_ifs with hr
    · have hK : 0 < K := by
        rcases Nat.eq_zero_or_pos K with h | h
        · subst h; simp at hr; omega
        · exact h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (bitsVal_lt _ _ _),
        testBit_bitsVal _ _ _ _ (Nat.mod_lt _ hK)]
      have := Nat.div_add_mod (j - eb) K
      rw [show eb + (j - eb) / K * K + (j - eb) % K = j by rw [mul_comm]; omega,
        getD_eq_getElem' h2]
    · rfl
theorem zadd_cast (K v : ℕ) (c : ℤ) :
    ((zadd K v c : ℕ) : ZMod (2 ^ K)) = (v : ZMod (2 ^ K)) + (c : ZMod (2 ^ K)) := by
  unfold zadd
  have h0 : (0 : ℤ) ≤ ((v : ℤ) + c) % (2 ^ K : ℤ) := Int.emod_nonneg _ (by positivity)
  have : ((((v : ℤ) + c) % (2 ^ K : ℤ)).toNat : ZMod (2 ^ K)) =
      ((((v : ℤ) + c) % (2 ^ K : ℤ) : ℤ) : ZMod (2 ^ K)) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  rw [this]
  have h2 := ZMod.intCast_mod ((v : ℤ) + c) (2 ^ K)
  push_cast at h2
  rw [h2]
theorem setFields_final (cat : List Bool) (eb K nf : ℕ) (hnf : 1 ≤ nf)
    (hlen : eb + nf * K ≤ cat.length) (c : ℤ) :
    setFields cat eb K nf (Function.update (fun f => ((bitsVal cat (eb + f * K) K : ℕ) : ZMod (2 ^ K))) 0
      (((bitsVal cat eb K : ℕ) : ZMod (2 ^ K)) + (c : ZMod (2 ^ K)))) =
      bitsSet cat eb K (zadd K (bitsVal cat eb K) c) := by
  have := bitsSet_setFields cat eb K nf
    (fun f => ((bitsVal cat (eb + f * K) K : ℕ) : ZMod (2 ^ K))) (f := 0) (by omega)
    (zadd K (bitsVal cat eb K) c)
  rw [setFields_self cat eb K nf hlen, zadd_cast] at this
  simpa using this.symm
theorem fieldVal_cast {K : ℕ} (a : ZMod (2 ^ K)) : ((a.val : ℕ) : ZMod (2 ^ K)) = a :=
  ZMod.natCast_zmod_val a
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
structure Env where
  x : List Bool
  w : ℕ
  cat0 : List Bool
  out0 : List Bool
  eb : ℕ
  K : ℕ
  nf : ℕ
  sz : ℕ
  tb : ℕ
  oscr : ℕ
  KR : Reg
  Pinv : St NR → Prop
  O : KOps
  htb : tb + engScr + oscr ≤ NR
  hK : 1 ≤ K
  hfit : eb + nf * K ≤ cat0.length
  hsz : nf * K ≤ sz
  hlen : cat0.length < 2 ^ w
  hw : 4 ≤ w
  hKR : ¬ Scr tb (engScr + oscr) KR
  hstab : EngStable Pinv tb (engScr + oscr) eb sz
  hO : KOK O
variable (E : Env)
def r (k : ℕ) : Reg := rg (E.tb + k)
theorem r_def (k : ℕ) : r E k = rg (E.tb + k) := rfl
def Cl (hi : ℕ) (q : Reg) : Prop :=
  (E.tb + 8 ≤ q.val ∧ q.val < E.tb + hi) ∨ (E.tb + 128 ≤ q.val ∧ q.val < E.tb + 128 + E.oscr)
def Fr (hi : ℕ) (s s' : St NR) : Prop := ∀ q, ¬ Cl E hi q → s'.reg q = s.reg q
def Base (s : St NR) (g : ℕ → ZMod (2 ^ E.K)) : Prop :=
  E.Pinv s ∧ RegOK E.w s ∧ HeadsOK E.x s ∧ s.cat = setFields E.cat0 E.eb E.K E.nf g ∧
    s.out = E.out0 ∧ s.reg E.KR = E.K
def Ku : ℕ := 100 * (E.K + 2) ^ 2 * (E.cat0.length + E.w + 2)
variable {E}
theorem Env.htb' : E.tb + 128 + E.oscr ≤ 512 := E.htb
theorem Env.hKR' : ¬ (E.tb ≤ E.KR.val ∧ E.KR.val < E.tb + (128 + E.oscr)) := E.hKR
theorem r_val {k : ℕ} (hk : k < 128) : (r E k).val = E.tb + k := by
  unfold r; rw [rg_val]; have := E.htb'; show E.tb + k < 512; omega
@[simp] theorem r_inj {a b : ℕ} (ha : a < 128) (hb : b < 128) : r E a = r E b ↔ a = b := by
  constructor
  · intro h; have := congrArg Fin.val h; rw [r_val ha, r_val hb] at this; omega
  · intro h; rw [h]
theorem Cl_r {hi k : ℕ} (hk : k < 128) : Cl E hi (r E k) ↔ 8 ≤ k ∧ k < hi := by
  unfold Cl; rw [r_val hk]; constructor
  · rintro (h | h) <;> omega
  · intro h; left; omega
theorem KR_not_Cl {hi : ℕ} (hhi : hi ≤ 128) : ¬ Cl E hi E.KR := by
  have := E.hKR'; unfold Cl; omega
theorem notScr_notCl {hi : ℕ} (hhi : hi ≤ 128) {q : Reg} (h : ¬ Scr E.tb (engScr + E.oscr) q) :
    ¬ Cl E hi q := by
  unfold Cl; simp only [Scr, engScr] at h; omega
@[simp] theorem KR_ne_r {k : ℕ} (hk : k < 128) : E.KR ≠ r E k := by
  intro h; have := E.hKR'; rw [h, r_val hk] at this; omega
theorem ne_of_Cl {hi : ℕ} {q q' : Reg} (h : Cl E hi q) (h' : ¬ Cl E hi q') : q ≠ q' := by
  intro e; subst e; exact h' h
theorem Cl_mono {hi hi' : ℕ} (h : hi ≤ hi') {q : Reg} (hq : Cl E hi q) : Cl E hi' q := by
  unfold Cl at *; omega
theorem Fr.refl (hi : ℕ) (s : St NR) : Fr E hi s s := fun _ _ => rfl
theorem Fr.trans {hi : ℕ} {s₁ s₂ s₃ : St NR} (h₁ : Fr E hi s₁ s₂) (h₂ : Fr E hi s₂ s₃) :
    Fr E hi s₁ s₃ := fun q hq => (h₂ q hq).trans (h₁ q hq)
theorem Fr.mono {hi hi' : ℕ} (h : hi ≤ hi') {s s' : St NR} (hf : Fr E hi s s') : Fr E hi' s s' :=
  fun q hq => hf q (fun hc => hq (Cl_mono h hc))
theorem Fr.setReg {hi : ℕ} {s : St NR} {q : Reg} (hq : Cl E hi q) (v : ℕ) :
    Fr E hi s (CatalyticMatching.Impl.setReg s q v) := by
  intro q' hq'; rw [setReg_reg, if_neg (fun e => hq' (by rw [e]; exact hq))]
theorem Base.next {s s' : St NR} {g g' : ℕ → ZMod (2 ^ E.K)} {hi : ℕ} (hhi : hi ≤ 128)
    (hB : Base E s g) (hc : s'.cat = setFields E.cat0 E.eb E.K E.nf g') (ho : s'.out = s.out)
    (hR : RegOK E.w s') (hH : HeadsOK E.x s') (hf : Fr E hi s s') : Base E s' g' := by
  obtain ⟨hP, -, -, hcat, hout, hK⟩ := hB
  refine ⟨?_, hR, hH, hc, ho.trans hout, ?_⟩
  · refine E.hstab s s' hP (fun q hq => hf q (notScr_notCl hhi hq)) ?_ ho ?_
    · rw [hc, hcat]; simp
    · intro i hi'
      rw [hc, hcat, getD_setFields_out, getD_setFields_out] <;>
        · have := E.hsz; omega
  · rw [hf _ (KR_not_Cl hhi), hK]
theorem Base.setReg {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} {hi : ℕ} (hhi : hi ≤ 128)
    (hB : Base E s g) {q : Reg} (hq : Cl E hi q) {v : ℕ} (hv : v < 2 ^ E.w) :
    Base E (CatalyticMatching.Impl.setReg s q v) g := by
  refine hB.next hhi hB.2.2.2.1 rfl ?_ hB.2.2.1 (Fr.setReg hq v)
  intro q'; rw [setReg_reg]; split_ifs
  · exact hv
  · exact hB.2.1 q'
theorem T_set {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} (hB : Base E s g) {o : Op NR} {q : Reg} {v : ℕ}
    (ho : o.sem E.x E.w s = CatalyticMatching.Impl.setReg s q v) (hq : Cl E 128 q) (hv : v < 2 ^ E.w)
    {Q : St NR → Prop} (hQ : Base E (CatalyticMatching.Impl.setReg s q v) g →
      Q (CatalyticMatching.Impl.setReg s q v)) :
    Terminates E.x E.w (.op o) s Q 1 :=
  Terminates.op (by rw [ho]; exact hQ (hB.setReg le_rfl hq hv)) le_rfl
theorem T_set' {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} (hB : Base E s g) (o : Op NR) {q : Reg} {v : ℕ}
    (ho : o.sem E.x E.w s = CatalyticMatching.Impl.setReg s q v) (hq : Cl E 128 q) (hv : v < 2 ^ E.w) :
    Terminates E.x E.w (.op o) s
      (fun s' => s' = CatalyticMatching.Impl.setReg s q v ∧ Base E s' g) 1 :=
  Terminates.op (by rw [ho]; exact ⟨rfl, hB.setReg le_rfl hq hv⟩) le_rfl
theorem two_pow_w : (16 : ℕ) ≤ 2 ^ E.w := by
  calc (16 : ℕ) = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ E.w := Nat.pow_le_pow_right (by norm_num) E.hw
theorem field_fit {f : ℕ} (hf : f < E.nf) : E.eb + f * E.K + E.K ≤ E.cat0.length := by
  have := E.hfit
  have : (f + 1) * E.K ≤ E.nf * E.K := Nat.mul_le_mul_right _ hf
  rw [add_mul, one_mul] at this; omega
theorem field_disj {f f' : ℕ} (h : f ≠ f') : Disj (E.eb + f * E.K) (E.eb + f' * E.K) E.K := by
  unfold Disj
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left; have : (f + 1) * E.K ≤ f' * E.K := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at this; omega
  · right; have : (f' + 1) * E.K ≤ f * E.K := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at this; omega
theorem kScr_Cl {q : Reg} (h : Scr (E.tb + 8) kScr q) : Cl E 40 q := by
  unfold Cl; simp only [Scr, kScr] at h; omega
theorem kAdd {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} (hB : Base E s g) (a sg mag sh : Reg)
    (hregs : ∀ q ∈ [a, sg, mag, sh], ¬ Cl E 40 q) {f : ℕ} (hf : f < E.nf)
    (ha : s.reg a = E.eb + f * E.K) (hmag : 2 * s.reg mag < 2 ^ E.w) :
    Terminates E.x E.w (E.O.addVal a sg mag sh E.KR (E.tb + 8)) s
      (fun s' => Base E s' (Function.update g f
          (g f + ((sgn (s.reg sg) * s.reg mag * 2 ^ s.reg sh : ℤ) : ZMod (2 ^ E.K)))) ∧
        Fr E 40 s s') (Ku E) := by
  obtain ⟨hP, hR, hH, hcat, hout, hK⟩ := hB
  have hlen : s.cat.length = E.cat0.length := by rw [hcat]; simp
  have h := E.hO.addVal E.x E.w a sg mag sh E.KR (E.tb + 8) s (by have := E.htb'; show E.tb + 8 + 32 ≤ 512; omega)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact fun hs => (hregs _ (by simp)) (kScr_Cl hs)
      · exact fun hs => (hregs _ (by simp)) (kScr_Cl hs)
      · exact fun hs => (hregs _ (by simp)) (kScr_Cl hs)
      · exact fun hs => (hregs _ (by simp)) (kScr_Cl hs)
      · exact fun hs => KR_not_Cl (hi := 40) (by norm_num) (kScr_Cl hs))
    hR (by rw [hK]; exact E.hK) hH.2 (by rw [ha, hK, hlen]; exact field_fit hf)
    (by rw [hlen]; exact E.hlen) hmag
  refine (Terminates.withInv h hR hH).mono ?_ ?_
  · rintro s' ⟨⟨hc, hfr, ho, -, -⟩, hR', hH', -⟩
    have hfr' : Fr E 40 s s' := fun q hq => hfr q (fun hs => hq (kScr_Cl hs))
    refine ⟨Base.next (by norm_num) ⟨hP, hR, hH, hcat, hout, hK⟩ ?_ ho hR' hH' hfr', hfr'⟩
    rw [hc, ha, hK, hcat, bitsVal_setFields _ _ _ _ _ hf E.hfit, bitsSet_setFields _ _ _ _ _ hf,
      zadd_cast, fieldVal_cast]
  · unfold Ku
    have : (E.K + 2) ≤ (E.K + 2) ^ 2 := by nlinarith
    rw [hK, hlen]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
theorem kMul {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} (hB : Base E s g) (ra a b sg : Reg)
    (hregs : ∀ q ∈ [ra, a, b, sg], ¬ Cl E 40 q) {fr fa fb : ℕ} (hfr : fr < E.nf) (hfa : fa < E.nf)
    (hfb : fb < E.nf) (h1 : fr ≠ fa) (h2 : fr ≠ fb)
    (hra : s.reg ra = E.eb + fr * E.K) (ha : s.reg a = E.eb + fa * E.K)
    (hb : s.reg b = E.eb + fb * E.K) :
    Terminates E.x E.w (E.O.mulAdd ra a b sg E.KR (E.tb + 8)) s
      (fun s' => Base E s' (Function.update g fr
          (g fr + ((sgn (s.reg sg) : ℤ) : ZMod (2 ^ E.K)) * g fa * g fb)) ∧ Fr E 40 s s') (Ku E) := by
  obtain ⟨hP, hR, hH, hcat, hout, hK⟩ := hB
  have hlen : s.cat.length = E.cat0.length := by rw [hcat]; simp
  have h := E.hO.mulAdd E.x E.w ra a b sg E.KR (E.tb + 8) s (by have := E.htb'; show E.tb + 8 + 32 ≤ 512; omega)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact fun hs => (hregs _ (by simp)) (kScr_Cl hs)
      · exact fun hs => (hregs _ (by simp)) (kScr_Cl hs)
      · exact fun hs => (hregs _ (by simp)) (kScr_Cl hs)
      · exact fun hs => (hregs _ (by simp)) (kScr_Cl hs)
      · exact fun hs => KR_not_Cl (hi := 40) (by norm_num) (kScr_Cl hs))
    hR (by rw [hK]; exact E.hK) hH.2 (by rw [hra, hK, hlen]; exact field_fit hfr)
    (by rw [ha, hK, hlen]; exact field_fit hfa) (by rw [hb, hK, hlen]; exact field_fit hfb)
    (by rw [hlen]; exact E.hlen) (by rw [hra, ha, hK]; exact field_disj h1)
    (by rw [hra, hb, hK]; exact field_disj h2)
  refine (Terminates.withInv h hR hH).mono ?_ ?_
  · rintro s' ⟨⟨hc, hfr', ho, -, -⟩, hR', hH', -⟩
    have hfr'' : Fr E 40 s s' := fun q hq => hfr' q (fun hs => hq (kScr_Cl hs))
    refine ⟨Base.next (by norm_num) ⟨hP, hR, hH, hcat, hout, hK⟩ ?_ ho hR' hH' hfr'', hfr''⟩
    rw [hc, hra, ha, hb, hK, hcat, bitsVal_setFields _ _ _ _ _ hfr E.hfit,
      bitsVal_setFields _ _ _ _ _ hfa E.hfit, bitsVal_setFields _ _ _ _ _ hfb E.hfit,
      bitsSet_setFields _ _ _ _ _ hfr, zadd_cast, fieldVal_cast]
    push_cast; rw [fieldVal_cast, fieldVal_cast]
  · unfold Ku; rw [hK, hlen]
def addrM (KR dst base idx t : Reg) : Prog NR :=
  .seq (.op (.mov dst base)) (.seq (.op (.clr t)) (forUp t idx (.op (.add dst KR))))
theorem addrM_spec {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} (hB : Base E s g) {dst base idx t : Reg}
    (hdst : Cl E 128 dst) (ht : Cl E 128 t) (h1 : dst ≠ t) (h2 : dst ≠ idx) (h3 : t ≠ idx)
    (h4 : dst ≠ base) (hfit : s.reg base + s.reg idx * E.K < 2 ^ E.w) :
    Terminates E.x E.w (addrM E.KR dst base idx t) s
      (fun s' => Base E s' g ∧ s'.reg dst = s.reg base + s.reg idx * E.K ∧
        ∀ q, q ≠ dst → q ≠ t → s'.reg q = s.reg q) (3 * s.reg idx + 5) := by
  have hKd : E.KR ≠ dst := fun e => KR_not_Cl (le_refl 128) (e ▸ hdst)
  have hKt : E.KR ≠ t := fun e => KR_not_Cl (le_refl 128) (e ▸ ht)
  set N := s.reg idx
  refine Terminates.seq' (T_set' hB (.mov dst base) rfl hdst (hB.2.1 _)) ?_
    (show 1 + (1 + (N + 1) * (1 + 2)) ≤ 3 * N + 5 by ring_nf; omega)
  rintro s1 ⟨rfl, hB1⟩
  refine Terminates.seq (T_set' hB1 (.clr t) rfl ht (by positivity)) ?_
  rintro s2 ⟨rfl, hB2⟩
  have key := forUpE (x := E.x) (w := E.w) (i := t) (n := idx) (body := .op (.add dst E.KR))
    (fun k s' => Base E s' g ∧ s'.reg dst = s.reg base + k * E.K ∧
      ∀ q, q ≠ dst → q ≠ t → s'.reg q = s.reg q) N 1
    (by have := hB.2.1 idx; exact this) h3
    (by
      intro k s' hk ⟨hB', hd, hfr⟩ hi hn
      have hlt : s.reg base + (k + 1) * E.K < 2 ^ E.w := by
        have : (k + 1) * E.K ≤ N * E.K := Nat.mul_le_mul_right _ hk
        omega
      refine Terminates.op ?_ le_rfl
      have hv : (s'.reg dst + s'.reg E.KR) % 2 ^ E.w = s.reg base + (k + 1) * E.K := by
        rw [hd, hB'.2.2.2.2.2, Nat.mod_eq_of_lt (by rw [add_mul, one_mul] at hlt; omega)]; ring
      simp only [Op.sem, hv]
      refine ⟨⟨(hB'.setReg le_rfl hdst (hv ▸ Nat.mod_lt _ (by positivity))).setReg le_rfl ht
          (by have := hB.2.1 idx; omega), ?_, ?_⟩, ?_, ?_⟩
      · simp [h1]
      · intro q hq1 hq2; simp [hq1, hq2, hfr q hq1 hq2]
      · simp [Ne.symm h1, hi]
      · simp [Ne.symm h2, hn])
  refine (key _ ⟨hB2, ?_, ?_⟩ (by simp) (by simp [Ne.symm h3, Ne.symm h2, N])).mono ?_ ?_
  · simp [h1]
  · intro q hq1 hq2; simp [hq1, hq2]
  · rintro s' ⟨⟨hB', hd, hfr⟩, -, -⟩; exact ⟨hB', hd, hfr⟩
  · ring_nf; omega
def idxM (dst a m n t : Reg) : Prog NR :=
  .seq (.op (.mov dst a)) (.seq (.op (.clr t)) (forUp t m (.op (.add dst n))))
theorem idxM_spec {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} (hB : Base E s g) {dst a m n t : Reg}
    (hdst : Cl E 128 dst) (ht : Cl E 128 t) (h1 : dst ≠ t) (h2 : dst ≠ m) (h3 : t ≠ m)
    (h4 : dst ≠ n) (h5 : t ≠ n) (hfit : s.reg a + s.reg m * s.reg n < 2 ^ E.w) :
    Terminates E.x E.w (idxM dst a m n t) s
      (fun s' => Base E s' g ∧ s'.reg dst = s.reg a + s.reg m * s.reg n ∧
        ∀ q, q ≠ dst → q ≠ t → s'.reg q = s.reg q) (3 * s.reg m + 5) := by
  set N := s.reg m
  refine Terminates.seq' (T_set' hB (.mov dst a) rfl hdst (hB.2.1 _)) ?_
    (show 1 + (1 + (N + 1) * (1 + 2)) ≤ 3 * N + 5 by ring_nf; omega)
  rintro s1 ⟨rfl, hB1⟩
  refine Terminates.seq (T_set' hB1 (.clr t) rfl ht (by positivity)) ?_
  rintro s2 ⟨rfl, hB2⟩
  have key := forUpE (x := E.x) (w := E.w) (i := t) (n := m) (body := .op (.add dst n))
    (fun k s' => Base E s' g ∧ s'.reg dst = s.reg a + k * s.reg n ∧
      ∀ q, q ≠ dst → q ≠ t → s'.reg q = s.reg q) N 1
    (hB.2.1 m) h3
    (by
      intro k s' hk ⟨hB', hd, hfr⟩ hi hn
      have hlt : s.reg a + (k + 1) * s.reg n < 2 ^ E.w := by
        have : (k + 1) * s.reg n ≤ N * s.reg n := Nat.mul_le_mul_right _ hk
        omega
      refine Terminates.op ?_ le_rfl
      have hnn : s'.reg n = s.reg n := hfr n (Ne.symm h4) (Ne.symm h5)
      have hv : (s'.reg dst + s'.reg n) % 2 ^ E.w = s.reg a + (k + 1) * s.reg n := by
        rw [hd, hnn, Nat.mod_eq_of_lt (by rw [add_mul, one_mul] at hlt; omega)]; ring
      simp only [Op.sem, hv]
      refine ⟨⟨(hB'.setReg le_rfl hdst (hv ▸ Nat.mod_lt _ (by positivity))).setReg le_rfl ht
          (by have := hB.2.1 m; omega), ?_, ?_⟩, ?_, ?_⟩
      · simp [h1]
      · intro q hq1 hq2; simp [hq1, hq2, hfr q hq1 hq2]
      · simp [Ne.symm h1, hi]
      · simp [Ne.symm h2, hn])
  refine (key _ ⟨hB2, ?_, ?_⟩ (by simp) (by simp [Ne.symm h3, Ne.symm h2, N])).mono ?_ ?_
  · simp [h1]
  · intro q hq1 hq2; simp [hq1, hq2]
  · rintro s' ⟨⟨hB', hd, hfr⟩, -, -⟩; exact ⟨hB', hd, hfr⟩
  · ring_nf; omega
def negM (dst a : Reg) : Prog NR :=
  .ite (.zero a) (.seq (.op (.clr dst)) (.op (.inc dst))) (.op (.clr dst))
def negv (v : ℕ) : ℕ := if v = 0 then 1 else 0
theorem sgn_negv (v : ℕ) : sgn (negv v) = - sgn v := by
  unfold negv sgn; split_ifs <;> simp_all
theorem negM_spec {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} (hB : Base E s g) {dst a : Reg}
    (hdst : Cl E 128 dst) :
    Terminates E.x E.w (negM dst a) s
      (fun s' => Base E s' g ∧ s'.reg dst = negv (s.reg a) ∧
        ∀ q, q ≠ dst → s'.reg q = s.reg q) 3 := by
  have h16 := two_pow_w (E := E)
  refine Terminates.ite (B := 2) ?_ ?_
  · intro hc
    simp only [Cond.eval, beq_iff_eq] at hc
    refine Terminates.seq' (B₂ := 1) (T_set' hB (.clr dst) rfl hdst (by omega)) ?_ le_rfl
    rintro s1 ⟨rfl, hB1⟩
    refine T_set hB1 (o := .inc dst) (q := dst) (v := 1) ?_ hdst (by omega) ?_
    · simp [Op.sem, setReg, Nat.mod_eq_of_lt (show 1 < 2 ^ E.w by omega)]
    · intro hB2; refine ⟨hB2, by simp [negv, hc], ?_⟩
      intro q hq; simp [hq]
  · intro hc
    simp only [Cond.eval, beq_eq_false_iff_ne] at hc
    refine (T_set hB (o := .clr dst) (q := dst) (v := 0) rfl hdst (by omega) ?_).mono (fun _ h => h) (by norm_num)
    intro hB2; refine ⟨hB2, by simp [negv, hc], ?_⟩
    intro q hq; simp [hq]
end CatalyticMatching.Impl.En
end

section
open scoped PowerSeries Polynomial
open Matrix BigOperators
namespace CatalyticMatching.Impl.En.BerkS
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def geom (D : Matrix ι ι R) : Matrix ι ι (PowerSeries R) :=
  fun i j => PowerSeries.mk (fun n => (D ^ n) i j)
noncomputable def pencil (D : Matrix ι ι R) : Matrix ι ι (PowerSeries R) :=
  1 - (PowerSeries.X : PowerSeries R) • (D.map PowerSeries.C)
omit [Fintype ι] in
private lemma coeff_oneMatrix (n : ℕ) (i j : ι) :
    PowerSeries.coeff n ((1 : Matrix ι ι (PowerSeries R)) i j) =
      (if n = 0 then (1 : Matrix ι ι R) i j else 0) := by
  by_cases h : i = j <;> simp [Matrix.one_apply,h,PowerSeries.coeff_one]
private lemma coeff_geom (D : Matrix ι ι R) (n : ℕ) (i j : ι) :
    PowerSeries.coeff n (geom D i j) = (D^n) i j := PowerSeries.coeff_mk _ _
lemma pencil_mul_geom (D : Matrix ι ι R) : pencil D * geom D = 1 := by
  rw [pencil, sub_mul, one_mul, Matrix.smul_mul]
  ext i j n
  change PowerSeries.coeff n (geom D i j - PowerSeries.X * (D.map PowerSeries.C * geom D) i j) = _
  rw [map_sub,coeff_geom,coeff_oneMatrix]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    simp only [Nat.succ_ne_zero,if_false,PowerSeries.coeff_succ_X_mul]
    rw [pow_succ']
    simp [Matrix.mul_apply,PowerSeries.coeff_C_mul,coeff_geom]
lemma geom_mul_pencil (D : Matrix ι ι R) : geom D * pencil D = 1 := by
  rw [pencil, mul_sub, mul_one, Matrix.mul_smul]
  ext i j n
  change PowerSeries.coeff n (geom D i j - PowerSeries.X * (geom D * D.map PowerSeries.C) i j) = _
  rw [map_sub,coeff_geom,coeff_oneMatrix]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    simp only [Nat.succ_ne_zero,if_false,PowerSeries.coeff_succ_X_mul]
    rw [pow_succ]
    simp [Matrix.mul_apply,PowerSeries.coeff_mul_C,coeff_geom]
private noncomputable abbrev pencilInvertible (D : Matrix ι ι R) : Invertible (pencil D) :=
  ⟨geom D,geom_mul_pencil D,pencil_mul_geom D⟩
lemma coe_revChar (D : Matrix ι ι R) : (D.charpolyRev : PowerSeries R) = (pencil D).det := by
  change Polynomial.coeToPowerSeries.ringHom D.charpolyRev = _
  rw [Matrix.charpolyRev, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> (simp [pencil,Matrix.map_apply,h]; exact mul_comm _ _)
noncomputable def seriesQuadratic (b c : ι → R) (D : Matrix ι ι R) : PowerSeries R :=
  ∑ i, ∑ j, PowerSeries.C (b i) * geom D i j * PowerSeries.C (c j)
lemma coeff_seriesQuadratic (b c : ι → R) (D : Matrix ι ι R) (n : ℕ) :
    PowerSeries.coeff n (seriesQuadratic b c D) = ∑ i, ∑ j, b i * (D^n) i j * c j := by
  simp [seriesQuadratic,PowerSeries.coeff_mul_C,PowerSeries.coeff_C_mul,coeff_geom]
lemma berk_block_series (a : R) (b c : ι → R) (D : Matrix ι ι R) :
    ((Matrix.fromBlocks (fun _ _ : Unit => a) (fun _ i => b i) (fun i _ => c i) D).charpolyRev :
      PowerSeries R) = (D.charpolyRev : PowerSeries R) * (1 - PowerSeries.X * PowerSeries.C a -
      PowerSeries.X ^ 2 * seriesQuadratic b c D) := by
  classical
  let a' : Matrix Unit Unit (PowerSeries R) := fun _ _ => 1 - PowerSeries.X * PowerSeries.C a
  let b' : Matrix Unit ι (PowerSeries R) := fun _ i => -(PowerSeries.X * PowerSeries.C (b i))
  let c' : Matrix ι Unit (PowerSeries R) := fun i _ => -(PowerSeries.X * PowerSeries.C (c i))
  let : Invertible (pencil D) := pencilInvertible D
  have hm : pencil (Matrix.fromBlocks (fun _ _ : Unit => a) (fun _ i => b i) (fun i _ => c i) D) =
      Matrix.fromBlocks a' b' c' (pencil D) := by
    ext (i|i) (j|j) <;> simp [pencil,Matrix.one_apply,Matrix.fromBlocks,Matrix.map_apply,a',b',c',Sum.elim]
  rw [coe_revChar,hm,Matrix.det_fromBlocks₂₂,coe_revChar]
  congr 1
  rw [Matrix.det_eq_elem_of_subsingleton _ ()]
  change 1 - PowerSeries.X * PowerSeries.C a - (b' * geom D * c') () () = _
  congr 1
  change (∑ j, (∑ i, b' () i * geom D i j) * c' j ()) = _
  simp only [Finset.sum_mul,seriesQuadratic,Finset.mul_sum,b',c']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
noncomputable def toeplitzCol (a : R) (b c : ι → R) (D : Matrix ι ι R) : ℕ → R
  | 0 => 1
  | 1 => -a
  | k+2 => -(∑ i, ∑ j, b i * (D^k) i j * c j)
private lemma toeplitzCoeff (a : R) (b c : ι → R) (D : Matrix ι ι R) (k : ℕ) :
    PowerSeries.coeff k (1 - PowerSeries.X * PowerSeries.C a -
      PowerSeries.X^2 * seriesQuadratic b c D) = toeplitzCol a b c D k := by
  rw [pow_two,mul_assoc]
  cases k with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff,toeplitzCol]
  | succ k =>
    simp only [map_sub,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_one,Nat.succ_ne_zero,
      if_false,zero_sub]
    cases k with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff,toeplitzCol]
    | succ k => simp [PowerSeries.coeff_succ_X_mul,coeff_seriesQuadratic,toeplitzCol]
theorem berkowitz_recurrence (a : R) (b c : ι → R) (D : Matrix ι ι R) (k : ℕ) :
    ((Matrix.fromBlocks (fun _ _ : Unit => a) (fun _ i => b i) (fun i _ => c i) D).charpolyRev).coeff k =
      ∑ j ∈ Finset.range (k+1), toeplitzCol a b c D (k-j) * D.charpolyRev.coeff j := by
  rw [← Polynomial.coeff_coe,berk_block_series,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_coe,toeplitzCoeff,mul_comm]
end CatalyticMatching.Impl.En.BerkS
end

section
open Matrix Finset
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
section IP
variable {R : Type*} [CommRing R]
def iprod (F : ℕ → ℕ → ℕ → R) (N : ℕ) (c : ℕ → R) : ℕ → ℕ → ℕ → R
  | _, 0, a => c a
  | m, n + 1, a => ∑ b ∈ range N, F m a b * iprod F N c (m + 1) n b
def e0 : ℕ → R := fun b => if b = 0 then 1 else 0
@[simp] theorem iprod_zero (F : ℕ → ℕ → ℕ → R) (N : ℕ) (c : ℕ → R) (m a : ℕ) :
    iprod F N c m 0 a = c a := rfl
theorem iprod_succ (F : ℕ → ℕ → ℕ → R) (N : ℕ) (c : ℕ → R) (m n a : ℕ) :
    iprod F N c m (n + 1) a = ∑ b ∈ range N, F m a b * iprod F N c (m + 1) n b := rfl
theorem iprod_map {S : Type*} [CommRing S] (φ : R →+* S) (F : ℕ → ℕ → ℕ → R) (N : ℕ)
    (c : ℕ → R) (m n a : ℕ) :
    φ (iprod F N c m n a) = iprod (fun m a b => φ (F m a b)) N (fun a => φ (c a)) m n a := by
  induction n generalizing m a with
  | zero => rfl
  | succ n ih => simp only [iprod_succ, map_sum, map_mul, ih]
end IP
def Dm (M : ℕ → ℕ → ℤ) (j a b : ℕ) : ℤ := if j < a ∧ j < b then M a b else 0
def bvec (M : ℕ → ℕ → ℤ) (j a : ℕ) : ℤ := if j < a then M j a else 0
def cvec (M : ℕ → ℕ → ℤ) (j b : ℕ) : ℤ := if j < b then M b j else 0
def innerF (M : ℕ → ℕ → ℤ) (j l m a b : ℕ) : ℤ :=
  if m = 0 then (if a = 0 then -bvec M j b else 0)
  else if m = l + 1 then (if b = 0 then cvec M j a else 0) else Dm M j a b
def tco (M : ℕ → ℕ → ℤ) (d j l : ℕ) : ℤ :=
  if l = 0 then 1 else if l = 1 then -M j j else iprod (innerF M j (l - 2)) d e0 0 l 0
def outerF (M : ℕ → ℕ → ℤ) (d k m a b : ℕ) : ℤ :=
  if m = 0 then (if a = 0 ∧ b = k then 1 else 0)
  else if m = d + 1 then (if a = 0 ∧ b = 0 then 1 else 0)
  else if b ≤ a then tco M d (m - 1) (a - b) else 0
def DmMat (M : ℕ → ℕ → ℤ) (j d : ℕ) : Matrix (Fin d) (Fin d) ℤ := fun a b => Dm M j a b
theorem inner_chain (M : ℕ → ℕ → ℤ) (j d l : ℕ) :
    iprod (innerF M j l) d e0 0 (l + 2) 0 =
      -(∑ a : Fin d, ∑ b : Fin d, bvec M j a * ((DmMat M j d) ^ l) a b * cvec M j b) := by
  have key : ∀ n, n ≤ l → ∀ a (ha : a < d), iprod (innerF M j l) d e0 (l + 1 - n) (n + 1) a =
      ∑ b : Fin d, ((DmMat M j d) ^ n) ⟨a, ha⟩ b * cvec M j b := by
    intro n
    induction n with
    | zero =>
      intro _ a ha
      rw [iprod_succ, Finset.sum_eq_single 0]
      · simp only [innerF, e0, pow_zero, if_true, mul_one, show l + 1 ≠ 0 by omega, if_false]
        rw [Fintype.sum_eq_single ⟨a, ha⟩]
        · simp [e0]
        · intro b hb; rw [Matrix.one_apply_ne (Ne.symm hb)]; simp
      · intro b _ hb; simp [e0, hb]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    | succ n ih =>
      intro hn a ha
      rw [show l + 1 - (n + 1) = l - n by omega, iprod_succ, show l - n + 1 = l + 1 - n by omega,
        Finset.sum_range]
      have hm0 : l - n ≠ 0 := by omega
      have hm1 : l - n ≠ l + 1 := by omega
      simp only [innerF, hm0, hm1, if_false]
      simp_rw [fun b : Fin d => ih (by omega) b.1 b.2]
      simp only [pow_succ', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [DmMat]; ring
  rw [iprod_succ, Finset.sum_range]
  simp only [innerF, if_true]
  rw [neg_eq_neg_one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := key l le_rfl a.1 a.2
  rw [show l + 1 - l = 1 by omega] at this
  rw [this, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.eta]; ring
abbrev Sb (d j : ℕ) := {a : Fin d // j ≤ a.val}
def Asub (M : ℕ → ℕ → ℤ) (d j : ℕ) : Matrix (Sb d j) (Sb d j) ℤ := fun a b => M a.1 b.1
theorem masked_pow (M : ℕ → ℕ → ℤ) (d j : ℕ) (l : ℕ) (a b : Sb d (j + 1)) :
    ((DmMat M j d) ^ l) a.1 b.1 = ((Asub M d (j + 1)) ^ l) a b := by
  induction l generalizing b with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg (fun e => h (Subtype.ext e)), if_neg h]
  | succ l ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply,
      ← Fintype.sum_subtype_add_sum_subtype (fun c : Fin d => j + 1 ≤ c.val)]
    have h2 : ∑ c : {c : Fin d // ¬ j + 1 ≤ c.val}, ((DmMat M j d) ^ l) a.1 c.1 * DmMat M j d c.1 b.1 = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have : ¬ j < c.1.val := by have := c.2; omega
      simp [DmMat, Dm, this]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih c]
    have h1 : j < c.1.val := by have := c.2; omega
    have h3 : j < b.1.val := by have := b.2; omega
    simp [DmMat, Dm, Asub, h1, h3]
theorem bilin_masked (M : ℕ → ℕ → ℤ) (d j l : ℕ) :
    ∑ a : Fin d, ∑ b : Fin d, bvec M j a * ((DmMat M j d) ^ l) a b * cvec M j b =
      ∑ x : Sb d (j + 1), ∑ y : Sb d (j + 1), M j x.1 * ((Asub M d (j + 1)) ^ l) x y * M y.1 j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun c : Fin d => j + 1 ≤ c.val)]
  have h0 : ∑ a : {c : Fin d // ¬ j + 1 ≤ c.val},
      ∑ b : Fin d, bvec M j a.1 * ((DmMat M j d) ^ l) a.1 b * cvec M j b = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    have : ¬ j < a.1.val := by have := a.2; omega
    simp [bvec, this]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Fintype.sum_subtype_add_sum_subtype (fun c : Fin d => j + 1 ≤ c.val)]
  have h1 : ∑ b : {c : Fin d // ¬ j + 1 ≤ c.val},
      bvec M j x.1 * ((DmMat M j d) ^ l) x.1 b.1 * cvec M j b.1 = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    have : ¬ j < b.1.val := by have := b.2; omega
    simp [cvec, this]
  rw [h1, add_zero]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hx : j < x.1.val := by have := x.2; omega
  have hy : j < y.1.val := by have := y.2; omega
  rw [masked_pow M d j l x y]
  simp [bvec, cvec, hx, hy]
def splitEquiv (d j : ℕ) (hj : j < d) : Sb d j ≃ Unit ⊕ Sb d (j + 1) where
  toFun a := if h : a.1.val = j then Sum.inl () else Sum.inr ⟨a.1, by have := a.2; omega⟩
  invFun
    | Sum.inl _ => ⟨⟨j, hj⟩, le_rfl⟩
    | Sum.inr b => ⟨b.1, by have := b.2; omega⟩
  left_inv a := by
    by_cases h : a.1.val = j
    · simp only [h, dite_true]; exact Subtype.ext (Fin.ext h.symm)
    · simp [h]
  right_inv b := by
    rcases b with u | b
    · simp
    · have : ¬ b.1.val = j := by have := b.2; omega
      simp [this]
theorem charpolyRev_reindex' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (A : Matrix m m ℤ) : (Matrix.reindex e e A).charpolyRev = A.charpolyRev := by
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, Matrix.charpoly_reindex]
theorem asub_step (M : ℕ → ℕ → ℤ) (d j : ℕ) (hj : j < d) (a : ℕ) :
    (Asub M d j).charpolyRev.coeff a =
      ∑ b ∈ range (a + 1), tco M d j (a - b) * (Asub M d (j + 1)).charpolyRev.coeff b := by
  have hre : Matrix.reindex (splitEquiv d j hj) (splitEquiv d j hj) (Asub M d j) =
      Matrix.fromBlocks (fun _ _ : Unit => M j j) (fun _ y => M j y.1) (fun x _ => M x.1 j)
        (Asub M d (j + 1)) := by
    ext (u | x) (v | y) <;> rfl
  rw [← charpolyRev_reindex' (splitEquiv d j hj), hre]
  have := BerkS.berkowitz_recurrence (M j j) (fun y : Sb d (j + 1) => M j y.1)
    (fun x : Sb d (j + 1) => M x.1 j) (Asub M d (j + 1)) a
  rw [this]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rcases (show a - b = 0 ∨ a - b = 1 ∨ ∃ l, a - b = l + 2 from by
    rcases Nat.lt_or_ge (a - b) 2 with h | h
    · omega
    · exact Or.inr (Or.inr ⟨a - b - 2, by omega⟩)) with h | h | ⟨l, h⟩
  · rw [h]; simp [BerkS.toeplitzCol, tco]
  · rw [h]; simp [BerkS.toeplitzCol, tco]
  · rw [h]
    simp only [BerkS.toeplitzCol, tco, show l + 2 ≠ 0 by omega, show l + 2 ≠ 1 by omega, if_false,
      show l + 2 - 2 = l by omega]
    rw [inner_chain, bilin_masked]
instance (d : ℕ) : IsEmpty (Sb d d) := ⟨fun a => by have := a.1.2; have := a.2; omega⟩
theorem chain_suffix (M : ℕ → ℕ → ℤ) (d k : ℕ) :
    ∀ n j, j + n = d → ∀ a, a ≤ d →
      iprod (outerF M d k) (d + 1) e0 (j + 1) (n + 1) a = (Asub M d j).charpolyRev.coeff a := by
  intro n
  induction n with
  | zero =>
    intro j hj a _
    have hj' : j = d := by omega
    subst hj'
    rw [iprod_succ, Finset.sum_eq_single 0]
    · have hr : (Asub M j j).charpolyRev = 1 := by
        unfold Matrix.charpolyRev; exact Matrix.det_isEmpty
      rw [hr, Polynomial.coeff_one]
      simp [outerF, e0, eq_comm]
    · intro b _ hb; simp [e0, hb]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  | succ n ih =>
    intro j hj a ha
    have hjd : j < d := by omega
    rw [iprod_succ, asub_step M d j hjd a]
    have hsub : range (a + 1) ⊆ range (d + 1) := Finset.range_subset_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb := mem_range.mp hb
      have h1 : j + 1 ≠ 0 := by omega
      have h2 : j + 1 ≠ d + 1 := by omega
      simp only [outerF, h1, h2, if_false, show b ≤ a by omega, if_true, show j + 1 - 1 = j by omega]
      rw [ih (j + 1) (by omega) b (by omega)]
    · intro b _ hb
      have : ¬ b ≤ a := by have := mem_range.not.mp hb; omega
      have h1 : j + 1 ≠ 0 := by omega
      have h3 : j ≠ d := by omega
      simp [outerF, h3, this]
theorem coeff_eq_iprod (M : ℕ → ℕ → ℤ) (d k : ℕ) (hk : k ≤ d) :
    (matOf d M).charpolyRev.coeff k = iprod (outerF M d k) (d + 1) e0 0 (d + 2) 0 := by
  have e : Matrix.reindex (Equiv.subtypeUnivEquiv (fun a : Fin d => Nat.zero_le a.val))
      (Equiv.subtypeUnivEquiv (fun a : Fin d => Nat.zero_le a.val)) (Asub M d 0) = matOf d M := by
    ext a b; rfl
  rw [← e, charpolyRev_reindex', iprod_succ, Finset.sum_eq_single k]
  · rw [chain_suffix M d k d 0 (by omega) k hk]; simp [outerF]
  · intro b _ hb; simp [outerF, hb]
  · intro h; exact absurd (mem_range.mpr (by omega)) h
end CatalyticMatching.Impl.En
end

section
open Finset
namespace CatalyticMatching.Impl.En
section Alg
variable {R : Type*} [CommRing R] (bU N L : ℕ) (F : ℕ → ℕ → ℕ → R)
def fu (m a : ℕ) : ℕ := bU + (a + m * N)
def lopP (s : R) (m : ℕ) (h : ℕ → R) (a B : ℕ) : ℕ → R := fun f =>
  if bU + m * N ≤ f ∧ f < bU + m * N + a then
    h f + s * ∑ b ∈ range N, F m (f - (bU + m * N)) b * h (fu bU N (m + 1) b)
  else if f = bU + m * N + a then h f + s * ∑ b ∈ range B, F m a b * h (fu bU N (m + 1) b)
  else h f
def lop (s : R) (m : ℕ) (h : ℕ → R) : ℕ → R := fun f =>
  if bU + m * N ≤ f ∧ f < bU + m * N + N then
    h f + s * ∑ b ∈ range N, F m (f - (bU + m * N)) b * h (fu bU N (m + 1) b)
  else h f
def fwdS (h : ℕ → R) : ℕ → ℕ → R
  | 0 => h
  | i + 1 => lop bU N F 1 (L - 1 - i) (fwdS h i)
def bwdS (h : ℕ → R) : ℕ → ℕ → R
  | 0 => h
  | i + 1 => lop bU N F (-1) i (bwdS h i)
def inj (h : ℕ → R) (c : R) : ℕ → R := Function.update h (fu bU N L 0) (h (fu bU N L 0) + c)
variable {bU N L F}
theorem lopP_zero (s : R) (m : ℕ) (h : ℕ → R) : lopP bU N F s m h 0 0 = h := by
  funext f; unfold lopP; split_ifs <;> first | (exfalso; omega) | simp
theorem lopP_next (s : R) (m : ℕ) (h : ℕ → R) (a : ℕ) (ha : a < N) :
    lopP bU N F s m h a N = lopP bU N F s m h (a + 1) 0 := by
  funext f; unfold lopP
  by_cases h1 : bU + m * N ≤ f ∧ f < bU + m * N + a
  · rw [if_pos h1, if_pos ⟨h1.1, by omega⟩]
  · rw [if_neg h1]
    by_cases h2 : f = bU + m * N + a
    · rw [if_pos h2, if_pos ⟨by omega, by omega⟩, h2, show bU + m * N + a - (bU + m * N) = a by omega]
    · rw [if_neg h2, if_neg (by omega)]
      split_ifs <;> simp
theorem lopP_full (s : R) (m : ℕ) (h : ℕ → R) : lopP bU N F s m h N 0 = lop bU N F s m h := by
  funext f; unfold lopP lop
  split_ifs <;> simp_all
theorem fu_lev (m a : ℕ) : fu bU N m a = bU + m * N + a := by unfold fu; ring
theorem lopP_step (s : R) (m : ℕ) (h : ℕ → R) (a B : ℕ) (ha : a < N) (hB : B < N) :
    lopP bU N F s m h a (B + 1) =
      Function.update (lopP bU N F s m h a B) (fu bU N m a)
        (lopP bU N F s m h a B (fu bU N m a) +
          s * F m a B * lopP bU N F s m h a B (fu bU N (m + 1) B)) := by
  have hr : lopP bU N F s m h a B (fu bU N (m + 1) B) = h (fu bU N (m + 1) B) := by
    unfold lopP; rw [fu_lev, if_neg (by rw [add_mul]; omega), if_neg (by rw [add_mul]; omega)]
  have hm : lopP bU N F s m h a B (fu bU N m a) =
      h (fu bU N m a) + s * ∑ b ∈ range B, F m a b * h (fu bU N (m + 1) b) := by
    unfold lopP; rw [fu_lev, if_neg (by omega), if_pos rfl]
  rw [hr, hm]
  funext f
  by_cases hf : f = fu bU N m a
  · subst hf; rw [Function.update_self]; unfold lopP; rw [fu_lev, if_neg (by omega), if_pos rfl,
      sum_range_succ]; ring
  · rw [Function.update_of_ne hf]; unfold lopP; rw [fu_lev] at hf
    rw [if_neg (show ¬ f = bU + m * N + a from hf), if_neg (show ¬ f = bU + m * N + a from hf)]
theorem lop_lev (s : R) (m : ℕ) (h : ℕ → R) (a : ℕ) (ha : a < N) :
    lop bU N F s m h (fu bU N m a) = h (fu bU N m a) + s * ∑ b ∈ range N, F m a b * h (fu bU N (m + 1) b) := by
  unfold lop; rw [fu_lev, if_pos ⟨by omega, by omega⟩, show bU + m * N + a - (bU + m * N) = a by omega]
theorem lop_out (s : R) (m : ℕ) (h : ℕ → R) (f : ℕ) (hf : ¬ (bU + m * N ≤ f ∧ f < bU + m * N + N)) :
    lop bU N F s m h f = h f := by
  unfold lop; rw [if_neg hf]
theorem lop_neg (s : R) (m : ℕ) (h : ℕ → R) : lop bU N F (-s) m (lop bU N F s m h) = h := by
  funext f
  have hr : ∀ b ∈ range N, lop bU N F s m h (fu bU N (m + 1) b) = h (fu bU N (m + 1) b) := by
    intro b hb; apply lop_out; rw [fu_lev, add_mul]; have := mem_range.mp hb; omega
  by_cases hf : bU + m * N ≤ f ∧ f < bU + m * N + N
  · obtain ⟨a, ha, rfl⟩ : ∃ a, a < N ∧ f = fu bU N m a :=
      ⟨f - (bU + m * N), by omega, by rw [fu_lev]; omega⟩
    have hs : ∑ b ∈ range N, F m a b * lop bU N F s m h (fu bU N (m + 1) b) =
        ∑ b ∈ range N, F m a b * h (fu bU N (m + 1) b) := sum_congr rfl (fun b hb => by rw [hr b hb])
    rw [lop_lev _ _ _ _ ha, lop_lev _ _ _ _ ha, hs]; ring
  · rw [lop_out _ _ _ _ hf, lop_out _ _ _ _ hf]
theorem lop_update (s : R) (m : ℕ) (h : ℕ → R) (f0 : ℕ) (v : R)
    (h0 : f0 < bU + m * N ∨ bU + (m + 2) * N ≤ f0) :
    lop bU N F s m (Function.update h f0 v) = Function.update (lop bU N F s m h) f0 v := by
  funext f
  have hr : ∀ b ∈ range N, Function.update h f0 v (fu bU N (m + 1) b) = h (fu bU N (m + 1) b) := by
    intro b hb; rw [Function.update_of_ne]; rw [fu_lev]; have := mem_range.mp hb
    have e1 : (m + 2) * N = m * N + N + N := by ring
    have e2 : (m + 1) * N = m * N + N := by ring
    omega
  by_cases hf : f = f0
  · subst hf; rw [Function.update_self, lop_out]
    · simp
    · have : (m + 2) * N = m * N + N + N := by ring
      omega
  · rw [Function.update_of_ne hf]; unfold lop
    split_ifs
    · rw [Function.update_of_ne hf, sum_congr rfl (fun b hb => by rw [hr b hb])]
    · rw [Function.update_of_ne hf]
variable (bU N L F)
theorem fwdS_succ (h : ℕ → R) (i : ℕ) :
    fwdS bU N L F h (i + 1) = lop bU N F 1 (L - 1 - i) (fwdS bU N L F h i) := rfl
theorem bwdS_succ (h : ℕ → R) (i : ℕ) :
    bwdS bU N F h (i + 1) = lop bU N F (-1) i (bwdS bU N F h i) := rfl
variable {bU N L F}
theorem bwd_fwd (h : ℕ → R) : ∀ i, i ≤ L → bwdS bU N F (fwdS bU N L F h L) i = fwdS bU N L F h (L - i) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [bwdS_succ, ih (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, L - i = j + 1 := ⟨L - i - 1, by omega⟩
    rw [hj, fwdS_succ, show L - 1 - j = i by omega, show (-1 : R) = -(1 : R) from rfl, lop_neg,
      show L - (i + 1) = j by omega]
theorem fwdS_out (h : ℕ → R) : ∀ i, i ≤ L → ∀ f, ¬ (bU + (L - i) * N ≤ f ∧ f < bU + L * N) →
    fwdS bU N L F h i f = h f := by
  intro i
  induction i with
  | zero => intro _ f _; rfl
  | succ i ih =>
    intro hi f hf
    rw [fwdS_succ, lop_out]
    · apply ih (by omega)
      intro h'; apply hf
      have : (L - (i + 1)) * N ≤ (L - i) * N := Nat.mul_le_mul_right _ (by omega)
      omega
    · intro h'; apply hf
      have e1 : L - 1 - i = L - (i + 1) := by omega
      have e2 : (L - (i + 1)) * N + N = (L - i) * N := by
        rw [show L - i = L - (i + 1) + 1 by omega, add_mul, one_mul]
      have e3 : (L - i) * N ≤ L * N := Nat.mul_le_mul_right _ (by omega)
      rw [e1] at h'; omega
theorem fwdS_update (h : ℕ → R) (f0 : ℕ) (v : R) (h0 : f0 < bU ∨ bU + (L + 1) * N ≤ f0) :
    ∀ i, i ≤ L → fwdS bU N L F (Function.update h f0 v) i = Function.update (fwdS bU N L F h i) f0 v := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [fwdS_succ, fwdS_succ, ih (by omega), lop_update]
    have : (L - 1 - i + 2) * N ≤ (L + 1) * N := Nat.mul_le_mul_right _ (by omega)
    omega
theorem bwdS_update (h : ℕ → R) (f0 : ℕ) (v : R) (h0 : f0 < bU ∨ bU + (L + 1) * N ≤ f0) :
    ∀ i, i ≤ L → bwdS bU N F (Function.update h f0 v) i = Function.update (bwdS bU N F h i) f0 v := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [bwdS_succ, bwdS_succ, ih (by omega), lop_update]
    have : (i + 2) * N ≤ (L + 1) * N := Nat.mul_le_mul_right _ (by omega)
    omega
theorem fwd_lin (h : ℕ → R) (hN : 0 < N) : ∀ i, i ≤ L → ∀ a, a < N →
    fwdS bU N L F (inj bU N L h 1) i (fu bU N (L - i) a) - fwdS bU N L F h i (fu bU N (L - i) a) =
      iprod F N e0 (L - i) i a := by
  intro i
  induction i with
  | zero =>
    intro _ a ha
    simp only [fwdS, Nat.sub_zero, iprod_zero, inj, e0]
    by_cases h0 : a = 0
    · subst h0; simp
    · rw [Function.update_of_ne]; · simp [h0]
      unfold fu; omega
  | succ i ih =>
    intro hi a ha
    obtain ⟨m, hm⟩ : ∃ m, L - (i + 1) = m := ⟨_, rfl⟩
    have hm1 : L - i = m + 1 := by omega
    have hm2 : L - 1 - i = m := by omega
    rw [hm, fwdS_succ, fwdS_succ, hm2, lop_lev _ _ _ _ ha, lop_lev _ _ _ _ ha]
    have hout : ∀ g : ℕ → R, fwdS bU N L F g i (fu bU N m a) = g (fu bU N m a) := by
      intro g; apply fwdS_out g i (by omega); rw [hm1, fu_lev]; intro h'
      have e : (m + 1) * N = m * N + N := by ring
      omega
    rw [hout, hout]
    have hinj : inj bU N L h 1 (fu bU N m a) = h (fu bU N m a) := by
      unfold inj; rw [Function.update_of_ne]; rw [fu_lev, fu_lev]
      have : (m + 1) * N ≤ L * N := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul] at this; omega
    rw [hinj, iprod_succ]
    have hsum : ∀ b ∈ range N, F m a b * fwdS bU N L F (inj bU N L h 1) i (fu bU N (m + 1) b) -
        F m a b * fwdS bU N L F h i (fu bU N (m + 1) b) = F m a b * iprod F N e0 (m + 1) i b := by
      intro b hb
      rw [← mul_sub, ← hm1, ih (by omega) b (mem_range.mp hb)]
    rw [← sum_congr rfl hsum, sum_sub_distrib]; ring
theorem phase (h : ℕ → R) (fZ : ℕ) (τ : R) (hZ : fZ < bU ∨ bU + (L + 1) * N ≤ fZ) :
    bwdS bU N F (Function.update (fwdS bU N L F h L) fZ
        (fwdS bU N L F h L fZ + τ * fwdS bU N L F h L (fu bU N 0 0))) L =
      Function.update h fZ (h fZ + τ * fwdS bU N L F h L (fu bU N 0 0)) := by
  rw [bwdS_update _ _ _ hZ L le_rfl, bwd_fwd h L le_rfl, Nat.sub_self]
  have : fwdS bU N L F h L fZ = h fZ := by
    apply fwdS_out h L le_rfl
    have : L * N ≤ (L + 1) * N := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [this]; rfl
theorem inj_update (h : ℕ → R) (c : R) (fZ : ℕ) (v : R) (hZ : fZ ≠ fu bU N L 0) :
    inj bU N L (Function.update h fZ v) c = Function.update (inj bU N L h c) fZ v := by
  unfold inj; rw [Function.update_of_ne hZ.symm, Function.update_comm hZ]
theorem inj_inj (h : ℕ → R) : inj bU N L (inj bU N L h 1) (-1) = h := by
  unfold inj; funext f; by_cases hf : f = fu bU N L 0
  · subst hf; simp
  · simp [Function.update_of_ne hf]
theorem ip_total (g0 : ℕ → R) (fZ : ℕ) (σ : R) (hN : 0 < N)
    (hZ : fZ < bU ∨ bU + (L + 1) * N ≤ fZ) :
    let g1 := inj bU N L g0 1
    let X1 := fwdS bU N L F g1 L (fu bU N 0 0)
    let g5 := Function.update g0 fZ (g0 fZ + σ * X1)
    let X0 := fwdS bU N L F g5 L (fu bU N 0 0)
    Function.update g5 fZ (g5 fZ + (-σ) * X0) =
      Function.update g0 fZ (g0 fZ + σ * iprod F N e0 0 L 0) := by
  intro g1 X1 g5 X0
  have hne : fZ ≠ fu bU N L 0 := by
    unfold fu; have : (L + 1) * N = L * N + N := by ring
    omega
  have hX0 : X0 = fwdS bU N L F g0 L (fu bU N 0 0) := by
    show fwdS bU N L F g5 L (fu bU N 0 0) = _
    rw [fwdS_update _ _ _ hZ L le_rfl, Function.update_of_ne]
    have : N ≤ (L + 1) * N := Nat.le_mul_of_pos_left _ (by omega)
    unfold fu; omega
  have hlin := fwd_lin (bU := bU) (F := F) g0 hN L le_rfl 0 hN
  rw [Nat.sub_self] at hlin
  have : g5 fZ = g0 fZ + σ * X1 := by simp [g5]
  rw [this, Function.update_idem, hX0]
  congr 1
  rw [← hlin]; ring
end Alg
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
abbrev Adder := Reg → Reg → Reg → Reg → Reg → Prog NR
def AdderOK (E : Env) (C : St NR → Prop) (lv : ℕ) (ad : Adder) (F : ℕ → ℕ → ℕ → ZMod (2 ^ E.K))
    (dom : ℕ → ℕ → ℕ → Prop) (priv : ℕ → Prop) (A : ℕ) : Prop :=
  ∀ (mR aR bR sR XR : Reg) (s : St NR) (g : ℕ → ZMod (2 ^ E.K)) (fX : ℕ),
    (∀ q ∈ [mR, aR, bR, sR, XR], ¬ Cl E lv q) → Base E s g → C s →
    dom (s.reg mR) (s.reg aR) (s.reg bR) → fX < E.nf → ¬ priv fX →
    s.reg XR = E.eb + fX * E.K →
    Terminates E.x E.w (ad mR aR bR sR XR) s
      (fun s' => Base E s' (Function.update g fX
          (g fX + ((sgn (s.reg sR) : ℤ) : ZMod (2 ^ E.K)) * F (s.reg mR) (s.reg aR) (s.reg bR))) ∧
        Fr E lv s s') A
def ipR (tb lv k : ℕ) : Reg := rg (tb + (lv + k))
section Progs
variable (O : KOps) (tb : ℕ) (KR : Reg) (ad : Adder) (lv : ℕ) (NRg LRg uB EA ZA sg : Reg)
def stepP : Prog NR :=
  Prog.seq (idxM (ipR tb lv 9) (ipR tb lv 6) (ipR tb lv 5) NRg (ipR tb lv 10)) (Prog.seq (addrM KR (ipR tb lv 11) uB (ipR tb lv 9) (ipR tb lv 10)) (Prog.seq (idxM (ipR tb lv 9) (ipR tb lv 7) (ipR tb lv 8) NRg (ipR tb lv 10)) (Prog.seq (addrM KR (ipR tb lv 12) uB (ipR tb lv 9) (ipR tb lv 10)) (Prog.seq (O.mulAdd (ipR tb lv 11) EA (ipR tb lv 12) (ipR tb lv 3) KR (tb + 8)) (Prog.seq (ad (ipR tb lv 5) (ipR tb lv 6) (ipR tb lv 7) (ipR tb lv 0) EA) (Prog.seq (O.mulAdd (ipR tb lv 11) EA (ipR tb lv 12) (ipR tb lv 2) KR (tb + 8)) (ad (ipR tb lv 5) (ipR tb lv 6) (ipR tb lv 7) (ipR tb lv 1) EA)))))))
def levelP : Prog NR :=
  Prog.seq (.op (.mov (ipR tb lv 8) (ipR tb lv 5))) (Prog.seq (.op (.inc (ipR tb lv 8))) (Prog.seq (.op (.clr (ipR tb lv 6))) (forUp (ipR tb lv 6) NRg (Prog.seq (.op (.clr (ipR tb lv 7))) (forUp (ipR tb lv 7) NRg (stepP O tb KR ad lv NRg uB EA))))))
def fwdP : Prog NR :=
  Prog.seq (.op (.clr (ipR tb lv 2))) (Prog.seq (.op (.clr (ipR tb lv 3))) (Prog.seq (.op (.inc (ipR tb lv 3))) (Prog.seq (.op (.clr (ipR tb lv 4))) (forUp (ipR tb lv 4) LRg (Prog.seq (.op (.mov (ipR tb lv 5) LRg)) (Prog.seq (.op (.dec (ipR tb lv 5))) (Prog.seq (.op (.sub (ipR tb lv 5) (ipR tb lv 4))) (levelP O tb KR ad lv NRg uB EA))))))))
def bwdP : Prog NR :=
  Prog.seq (.op (.clr (ipR tb lv 2))) (Prog.seq (.op (.inc (ipR tb lv 2))) (Prog.seq (.op (.clr (ipR tb lv 3))) (Prog.seq (.op (.clr (ipR tb lv 4))) (forUp (ipR tb lv 4) LRg (Prog.seq (.op (.mov (ipR tb lv 5) (ipR tb lv 4))) (levelP O tb KR ad lv NRg uB EA))))))
def injP (sgr : Reg) : Prog NR :=
  Prog.seq (idxM (ipR tb lv 9) (ipR tb lv 0) LRg NRg (ipR tb lv 10)) (Prog.seq (addrM KR (ipR tb lv 12) uB (ipR tb lv 9) (ipR tb lv 10)) (O.addVal (ipR tb lv 12) sgr (ipR tb lv 1) (ipR tb lv 0) KR (tb + 8)))
def readP (τ τn : Reg) : Prog NR :=
  Prog.seq (.op (.mov (ipR tb lv 11) uB)) (Prog.seq (O.mulAdd ZA EA (ipR tb lv 11) τn KR (tb + 8)) (Prog.seq (O.addVal EA (ipR tb lv 0) (ipR tb lv 1) (ipR tb lv 0) KR (tb + 8)) (Prog.seq (O.mulAdd ZA EA (ipR tb lv 11) τ KR (tb + 8)) (O.addVal EA (ipR tb lv 1) (ipR tb lv 1) (ipR tb lv 0) KR (tb + 8)))))
def ipP : Prog NR :=
  Prog.seq (.op (.clr (ipR tb lv 0))) (Prog.seq (.op (.clr (ipR tb lv 1))) (Prog.seq (.op (.inc (ipR tb lv 1))) (Prog.seq (negM (ipR tb lv 13) sg) (Prog.seq (injP O tb KR lv NRg LRg uB (ipR tb lv 0)) (Prog.seq (fwdP O tb KR ad lv NRg LRg uB EA) (Prog.seq (readP O tb KR lv uB EA ZA sg (ipR tb lv 13)) (Prog.seq (bwdP O tb KR ad lv NRg LRg uB EA) (Prog.seq (injP O tb KR lv NRg LRg uB (ipR tb lv 1)) (Prog.seq (fwdP O tb KR ad lv NRg LRg uB EA) (Prog.seq (readP O tb KR lv uB EA ZA (ipR tb lv 13) sg) (bwdP O tb KR ad lv NRg LRg uB EA)))))))))))
end Progs
structure IPA (E : Env) where
  lv : ℕ
  NRg : Reg
  LRg : Reg
  uB : Reg
  EA : Reg
  ZA : Reg
  sg : Reg
  N : ℕ
  L : ℕ
  bU : ℕ
  fE : ℕ
  fZ : ℕ
  hlv1 : 40 ≤ lv
  hlv2 : lv + 16 ≤ 128
  hregs : ∀ q ∈ [NRg, LRg, uB, EA, ZA, sg], ¬ Cl E (lv + 16) q
  hN : 0 < N
  hblk : bU + (L + 1) * N ≤ E.nf
  hfE : fE < E.nf
  hfZ : fZ < E.nf
  hEo : fE < bU ∨ bU + (L + 1) * N ≤ fE
  hZo : fZ < bU ∨ bU + (L + 1) * N ≤ fZ
  hEZ : fE ≠ fZ
variable {E : Env}
def IPA.Ctx (P : IPA E) (C : St NR → Prop) (s : St NR) : Prop :=
  s.reg P.NRg = P.N ∧ s.reg P.LRg = P.L ∧ s.reg P.uB = E.eb + P.bU * E.K ∧
    s.reg P.EA = E.eb + P.fE * E.K ∧ s.reg P.ZA = E.eb + P.fZ * E.K ∧ C s
def IPF (E : Env) (lv : ℕ) (S : List ℕ) (s s' : St NR) : Prop :=
  ∀ q, ¬ Cl E lv q → (∀ k ∈ S, q ≠ r E (lv + k)) → s'.reg q = s.reg q
theorem ipR_eq (lv k : ℕ) : ipR E.tb lv k = r E (lv + k) := rfl
theorem IPF.get {lv : ℕ} {S : List ℕ} {s s' : St NR} (h : IPF E lv S s s') (hlv : lv + 16 ≤ 128)
    (hS : ∀ k ∈ S, k < 16) (k : ℕ) (hk : k ∉ S) (hk16 : k < 16) :
    s'.reg (r E (lv + k)) = s.reg (r E (lv + k)) := by
  apply h
  · rw [Cl_r (by omega)]; omega
  · intro k' hk' e
    have := hS k' hk'
    rw [r_inj (by omega) (by omega)] at e
    apply hk; rw [show k = k' by omega]; exact hk'
theorem r_Cl16 {lv k : ℕ} (hlv1 : 8 ≤ lv) (hlv : lv + 16 ≤ 128) (hk : k < 16) : Cl E (lv + 16) (r E (lv + k)) := by
  rw [Cl_r (by omega)]; omega
theorem r_notCl {lv k : ℕ} (hlv : lv + 16 ≤ 128) (hk : k < 16) : ¬ Cl E lv (r E (lv + k)) := by
  rw [Cl_r (by omega)]; omega
theorem IPF.param {lv : ℕ} {S : List ℕ} {s s' : St NR} (h : IPF E lv S s s') (hlv1 : 8 ≤ lv)
    (hlv : lv + 16 ≤ 128) (hS : ∀ k ∈ S, k < 16) {q : Reg} (hq : ¬ Cl E (lv + 16) q) :
    s'.reg q = s.reg q := by
  apply h q (fun hc => hq (Cl_mono (by omega) hc))
  intro k hk e; subst e; exact hq (r_Cl16 hlv1 hlv (hS k hk))
theorem IPF.fr {lv : ℕ} {S : List ℕ} {s s' : St NR} (h : IPF E lv S s s') (hlv1 : 8 ≤ lv)
    (hlv : lv + 16 ≤ 128) (hS : ∀ k ∈ S, k < 16) : Fr E (lv + 16) s s' :=
  fun _ hq => h.param hlv1 hlv hS hq
theorem IPF.trans {lv : ℕ} {S S' : List ℕ} {s₁ s₂ s₃ : St NR} (h₁ : IPF E lv S s₁ s₂)
    (h₂ : IPF E lv S' s₂ s₃) : IPF E lv (S ++ S') s₁ s₃ := by
  intro q hq hS
  rw [h₂ q hq (fun k hk => hS k (List.mem_append_right _ hk)),
    h₁ q hq (fun k hk => hS k (List.mem_append_left _ hk))]
theorem IPF.mono {lv : ℕ} {S S' : List ℕ} {s s' : St NR} (h : IPF E lv S s s') (hS : ∀ k ∈ S, k ∈ S') :
    IPF E lv S' s s' := fun q hq hq' => h q hq (fun k hk => hq' k (hS k hk))
theorem Fr.ipf {lv lv' : ℕ} {s s' : St NR} (h : Fr E lv' s s') (hl : lv' ≤ lv) (S : List ℕ) :
    IPF E lv S s s' := fun q hq _ => h q (fun hc => hq (Cl_mono hl hc))
theorem IPF.setReg {lv k : ℕ} {s : St NR} (v : ℕ) :
    IPF E lv [k] s (CatalyticMatching.Impl.setReg s (r E (lv + k)) v) := by
  intro q _ hq; rw [setReg_reg, if_neg (hq k (by simp))]
theorem IPF.of_eq {lv k : ℕ} {s u : St NR} {v : ℕ}
    (e : u = CatalyticMatching.Impl.setReg s (r E (lv + k)) v) : IPF E lv [k] s u := by
  subst e; exact IPF.setReg v
theorem IPF.two {lv a b : ℕ} {s s' : St NR}
    (h : ∀ q, q ≠ r E (lv + a) → q ≠ r E (lv + b) → s'.reg q = s.reg q) : IPF E lv [a, b] s s' :=
  fun q _ hq => h q (hq a (by simp)) (hq b (by simp))
theorem IPF.refl (lv : ℕ) (S : List ℕ) (s : St NR) : IPF E lv S s s := fun _ _ _ => rfl
theorem IPA.ctx_of {P : IPA E} {C : St NR → Prop}
    (hC : ∀ s s', C s → Fr E (P.lv + 16) s s' → C s') {s s' : St NR} (hc : P.Ctx C s)
    (hf : Fr E (P.lv + 16) s s') : P.Ctx C s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  have hr := P.hregs
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
  exact ⟨(hf _ hr.1).trans h1, (hf _ hr.2.1).trans h2, (hf _ hr.2.2.1).trans h3,
    (hf _ hr.2.2.2.1).trans h4, (hf _ hr.2.2.2.2.1).trans h5, hC s s' h6 hf⟩
theorem nf_lt_w : E.nf < 2 ^ E.w := by
  have := E.hfit; have := E.hlen; have : E.nf ≤ E.nf * E.K := Nat.le_mul_of_pos_right _ E.hK
  omega
theorem addr_lt_w {f : ℕ} (hf : f < E.nf) : E.eb + f * E.K < 2 ^ E.w := by
  have := field_fit (E := E) hf; have := E.hlen; omega
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
variable {E : Env}
def cAd (E : Env) : ℕ := 3 * E.nf + 5
def cStep (E : Env) (A : ℕ) : ℕ :=
  cAd E + (cAd E + (cAd E + (cAd E + (Ku E + (A + (Ku E + A))))))
def cLevel (E : Env) (A N : ℕ) : ℕ := 1 + (1 + (1 + (N + 1) * ((1 + (N + 1) * (cStep E A + 2)) + 2)))
theorem IPA.cl (P : IPA E) {k : ℕ} (hk : k < 16) : Cl E 128 (r E (P.lv + k)) := by
  have := P.hlv1; have := P.hlv2; rw [Cl_r (by omega)]; omega
theorem IPA.ncl40 (P : IPA E) {k : ℕ} (hk : k < 16) : ¬ Cl E 40 (r E (P.lv + k)) := by
  have := P.hlv1; have := P.hlv2; rw [Cl_r (by omega)]; omega
theorem IPA.ncl (P : IPA E) {k : ℕ} (hk : k < 16) : ¬ Cl E P.lv (r E (P.lv + k)) := by
  have := P.hlv2; rw [Cl_r (by omega)]; omega
theorem IPA.ne (P : IPA E) {a b : ℕ} (ha : a < 16) (hb : b < 16) (h : a ≠ b) :
    r E (P.lv + a) ≠ r E (P.lv + b) := by
  have := P.hlv2; rw [Ne, r_inj (by omega) (by omega)]; omega
theorem IPA.pne (P : IPA E) {q : Reg} (hq : ¬ Cl E (P.lv + 16) q) {k : ℕ} (hk : k < 16) :
    q ≠ r E (P.lv + k) := by
  intro e; subst e; exact hq (r_Cl16 (by have := P.hlv1; omega) P.hlv2 hk)
theorem IPA.pncl40 (P : IPA E) {q : Reg} (hq : ¬ Cl E (P.lv + 16) q) : ¬ Cl E 40 q :=
  fun h => hq (Cl_mono (by have := P.hlv1; omega) h)
theorem IPA.p (P : IPA E) : ¬ Cl E (P.lv + 16) P.NRg ∧ ¬ Cl E (P.lv + 16) P.LRg ∧
    ¬ Cl E (P.lv + 16) P.uB ∧ ¬ Cl E (P.lv + 16) P.EA ∧ ¬ Cl E (P.lv + 16) P.ZA ∧
    ¬ Cl E (P.lv + 16) P.sg := by
  have hr := P.hregs
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
  exact hr
theorem fu_lt (P : IPA E) {m a : ℕ} (hm : m ≤ P.L) (ha : a < P.N) : fu P.bU P.N m a < E.nf := by
  have := P.hblk; unfold fu
  have : (m + 1) * P.N ≤ (P.L + 1) * P.N := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul, one_mul] at this; omega
theorem fu_ne_out (P : IPA E) {m a f : ℕ} (hm : m ≤ P.L) (ha : a < P.N)
    (hf : f < P.bU ∨ P.bU + (P.L + 1) * P.N ≤ f) : fu P.bU P.N m a ≠ f := by
  have : (m + 1) * P.N ≤ (P.L + 1) * P.N := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul, one_mul] at this; unfold fu; omega
theorem fu_ne_lev (P : IPA E) {m a b : ℕ} (ha : a < P.N) :
    fu P.bU P.N m a ≠ fu P.bU P.N (m + 1) b := by
  unfold fu; rw [add_mul, one_mul]; omega
theorem step_alg {R : Type*} [CommRing R] (h : ℕ → R) (pa pb e : ℕ) (ha : pa ≠ e) (hb : pb ≠ e)
    (hab : pa ≠ pb) (sP sN c1 c2 v : R) (hs : sN = -sP) (hc1 : c1 = v) (hc2 : c2 = -v) :
    let h1 := Function.update h pa (h pa + sN * h e * h pb)
    let h2 := Function.update h1 e (h1 e + c1)
    let h3 := Function.update h2 pa (h2 pa + sP * h2 e * h2 pb)
    Function.update h3 e (h3 e + c2) = Function.update h pa (h pa + sP * v * h pb) := by
  intro h1 h2 h3
  subst hs hc1 hc2
  funext f
  by_cases hf : f = e
  · subst hf; simp [h1, h2, h3, Function.update_of_ne ha.symm]
  · rw [Function.update_of_ne hf]
    by_cases hf' : f = pa
    · subst hf'; simp only [h1, h2, h3, Function.update_self, Function.update_of_ne ha,
        Function.update_of_ne hb, Function.update_of_ne hab.symm, Function.update_of_ne ha.symm]
      ring
    · simp [h3, h2, h1, Function.update_of_ne hf', Function.update_of_ne hf]
theorem sgn_cast_zero : ((sgn 0 : ℤ) : ZMod (2 ^ E.K)) = 1 := by simp [sgn]
theorem sgn_cast_one : ((sgn 1 : ℤ) : ZMod (2 ^ E.K)) = -1 := by simp [sgn]
theorem step_spec (P : IPA E) {C : St NR → Prop} (hC : ∀ s s', C s → Fr E (P.lv + 16) s s' → C s')
    {ad : Adder} {F : ℕ → ℕ → ℕ → ZMod (2 ^ E.K)} {dom : ℕ → ℕ → ℕ → Prop} {priv : ℕ → Prop}
    {A : ℕ} (hAd : AdderOK E C P.lv ad F dom priv A)
    (hdom : ∀ m a b, m < P.L → a < P.N → b < P.N → dom m a b) (hpriv : ¬ priv P.fE)
    {s : St NR} {h : ℕ → ZMod (2 ^ E.K)} (hB : Base E s h) (hc : P.Ctx C s)
    (h0 : s.reg (r E (P.lv + 0)) = 0) (h1 : s.reg (r E (P.lv + 1)) = 1)
    {m a b vP : ℕ} (hm : s.reg (r E (P.lv + 5)) = m) (hmm : s.reg (r E (P.lv + 8)) = m + 1)
    (ha : s.reg (r E (P.lv + 6)) = a) (hb : s.reg (r E (P.lv + 7)) = b)
    (hsP : s.reg (r E (P.lv + 2)) = vP) (hsN : s.reg (r E (P.lv + 3)) = negv vP)
    (hmL : m < P.L) (haN : a < P.N) (hbN : b < P.N) :
    Terminates E.x E.w (stepP E.O E.tb E.KR ad P.lv P.NRg P.uB P.EA) s
      (fun s' => Base E s' (Function.update h (fu P.bU P.N m a)
          (h (fu P.bU P.N m a) + ((sgn vP : ℤ) : ZMod (2 ^ E.K)) * F m a b *
            h (fu P.bU P.N (m + 1) b))) ∧ IPF E P.lv [9, 10, 11, 12] s s') (cStep E A) := by
  have hl1 := P.hlv1; have hl2 := P.hlv2
  obtain ⟨pN, pL, pU, pE, pZ, pS⟩ := P.p
  obtain ⟨cN, cL, cU, cE, cZ, cC⟩ := hc
  have hS : ∀ k ∈ [9, 10, 11, 12], k < 16 := by decide
  have hnf := nf_lt_w (E := E)
  have hfa := fu_lt P (m := m) (a := a) (by omega) haN
  have hfb := fu_lt P (m := m + 1) (a := b) (by omega) hbN
  have hmN : (m + 1) * P.N ≤ P.L * P.N := Nat.mul_le_mul_right _ hmL
  have hm2N : (m + 2) * P.N ≤ (P.L + 1) * P.N := Nat.mul_le_mul_right _ (by omega)
  have hblk := P.hblk
  have e1 : (m + 1) * P.N = m * P.N + P.N := by ring
  have e2 : (m + 2) * P.N = m * P.N + P.N + P.N := by ring
  have e3 : (P.L + 1) * P.N = P.L * P.N + P.N := by ring
  have hLnf : P.L + 1 ≤ E.nf := by
    have : P.L + 1 ≤ (P.L + 1) * P.N := Nat.le_mul_of_pos_right _ P.hN
    omega
  refine Terminates.seq' ((idxM_spec hB (dst := r E (P.lv + 9)) (a := r E (P.lv + 6))
      (m := r E (P.lv + 5)) (n := P.NRg) (t := r E (P.lv + 10)) (P.cl (by omega)) (P.cl (by omega))
      (P.ne (by omega) (by omega) (by omega)) (P.ne (by omega) (by omega) (by omega))
      (P.ne (by omega) (by omega) (by omega)) (P.pne pN (by omega)).symm (P.pne pN (by omega)).symm
      (by rw [ha, hm, cN]; omega)).mono (fun _ h => h)
      (show _ ≤ cAd E by rw [hm]; unfold cAd; omega)) (fun s1 ⟨hB1, hv1, hf1⟩ => ?_) le_rfl
  have hF1 : IPF E P.lv [9, 10] s s1 := IPF.two hf1
  rw [ha, hm, cN] at hv1
  refine Terminates.seq' ((addrM_spec hB1 (dst := r E (P.lv + 11)) (base := P.uB)
      (idx := r E (P.lv + 9)) (t := r E (P.lv + 10)) (P.cl (by omega)) (P.cl (by omega))
      (P.ne (by omega) (by omega) (by omega)) (P.ne (by omega) (by omega) (by omega))
      (P.ne (by omega) (by omega) (by omega)) (P.pne pU (by omega)).symm
      (by rw [hv1, hF1.param (by omega) hl2 (by decide) pU, cU]
          have e : E.eb + P.bU * E.K + (a + m * P.N) * E.K = E.eb + fu P.bU P.N m a * E.K := by
            unfold fu; ring
          rw [e]; exact addr_lt_w hfa)).mono
      (fun _ h => h) (show _ ≤ cAd E by rw [hv1]; unfold cAd; have := hfa; unfold fu at this; omega))
      (fun s2 ⟨hB2, hv2, hf2⟩ => ?_) le_rfl
  have hF2 : IPF E P.lv [9, 10, 11, 10] s s2 := hF1.trans (IPF.two hf2)
  rw [hv1, hF1.param (by omega) hl2 (by decide) pU, cU] at hv2
  have hb2 : s2.reg (r E (P.lv + 7)) = b := by rw [hF2.get hl2 (by decide) 7 (by decide) (by omega), hb]
  have hmm2 : s2.reg (r E (P.lv + 8)) = m + 1 := by
    rw [hF2.get hl2 (by decide) 8 (by decide) (by omega), hmm]
  have hN2 : s2.reg P.NRg = P.N := by rw [hF2.param (by omega) hl2 (by decide) pN, cN]
  refine Terminates.seq' ((idxM_spec hB2 (dst := r E (P.lv + 9)) (a := r E (P.lv + 7))
      (m := r E (P.lv + 8)) (n := P.NRg) (t := r E (P.lv + 10)) (P.cl (by omega)) (P.cl (by omega))
      (P.ne (by omega) (by omega) (by omega)) (P.ne (by omega) (by omega) (by omega))
      (P.ne (by omega) (by omega) (by omega)) (P.pne pN (by omega)).symm (P.pne pN (by omega)).symm
      (by rw [hb2, hmm2, hN2]; omega)).mono (fun _ h => h)
      (show _ ≤ cAd E by rw [hmm2]; unfold cAd; omega)) (fun s3 ⟨hB3, hv3, hf3⟩ => ?_) le_rfl
  have hF3 : IPF E P.lv [9, 10, 11, 10, 9, 10] s s3 := hF2.trans (IPF.two hf3)
  rw [hb2, hmm2, hN2] at hv3
  refine Terminates.seq' ((addrM_spec hB3 (dst := r E (P.lv + 12)) (base := P.uB)
      (idx := r E (P.lv + 9)) (t := r E (P.lv + 10)) (P.cl (by omega)) (P.cl (by omega))
      (P.ne (by omega) (by omega) (by omega)) (P.ne (by omega) (by omega) (by omega))
      (P.ne (by omega) (by omega) (by omega)) (P.pne pU (by omega)).symm
      (by rw [hv3, hF3.param (by omega) hl2 (by decide) pU, cU]
          have e : E.eb + P.bU * E.K + (b + (m + 1) * P.N) * E.K = E.eb + fu P.bU P.N (m + 1) b * E.K := by
            unfold fu; ring
          rw [e]; exact addr_lt_w hfb)).mono
      (fun _ h => h) (show _ ≤ cAd E by rw [hv3]; unfold cAd; have := hfb; unfold fu at this; omega))
      (fun s4 ⟨hB4, hv4, hf4⟩ => ?_) le_rfl
  have hF4 : IPF E P.lv [9, 10, 11, 10, 9, 10, 12, 10] s s4 := hF3.trans (IPF.two hf4)
  rw [hv3, hF3.param (by omega) hl2 (by decide) pU, cU] at hv4
  have hpA4 : s4.reg (r E (P.lv + 11)) = E.eb + fu P.bU P.N m a * E.K := by
    rw [hf4 _ (P.ne (by omega) (by omega) (by omega)) (P.ne (by omega) (by omega) (by omega)),
      hf3 _ (P.ne (by omega) (by omega) (by omega)) (P.ne (by omega) (by omega) (by omega)), hv2]
    unfold fu; ring
  have hpB4 : s4.reg (r E (P.lv + 12)) = E.eb + fu P.bU P.N (m + 1) b * E.K := by
    rw [hv4]; unfold fu; ring
  have hE4 : s4.reg P.EA = E.eb + P.fE * E.K := by rw [hF4.param (by omega) hl2 (by decide) pE, cE]
  have hsN4 : s4.reg (r E (P.lv + 3)) = negv vP := by
    rw [hF4.get hl2 (by decide) 3 (by decide) (by omega), hsN]
  have hfaE : fu P.bU P.N m a ≠ P.fE := fu_ne_out P (by omega) haN P.hEo
  have hfbE : fu P.bU P.N (m + 1) b ≠ P.fE := fu_ne_out P (by omega) hbN P.hEo
  have hfab : fu P.bU P.N m a ≠ fu P.bU P.N (m + 1) b := fu_ne_lev P haN
  refine Terminates.seq' (kMul hB4 (r E (P.lv + 11)) P.EA (r E (P.lv + 12)) (r E (P.lv + 3))
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨P.ncl40 (by omega), P.pncl40 pE, P.ncl40 (by omega), P.ncl40 (by omega)⟩)
      hfa P.hfE hfb hfaE hfab hpA4 hE4 hpB4) (fun s5 ⟨hB5, hf5⟩ => ?_) le_rfl
  have hF5 : IPF E P.lv _ s s5 := hF4.trans (Fr.ipf hf5 hl1 [])
  have hctx : ∀ {s' : St NR} {S : List ℕ}, IPF E P.lv S s s' → (∀ k ∈ S, k < 16) →
      P.Ctx C s' := fun hF hS' => IPA.ctx_of hC ⟨cN, cL, cU, cE, cZ, cC⟩ (hF.fr (by omega) hl2 hS')
  have hS5 : ∀ k ∈ [9, 10, 11, 10, 9, 10, 12, 10], k < 16 := by decide
  have hS5' : ∀ k ∈ [9, 10, 11, 10, 9, 10, 12, 10] ++ [], k < 16 := by decide
  have hdomv : dom (s5.reg (r E (P.lv + 5))) (s5.reg (r E (P.lv + 6))) (s5.reg (r E (P.lv + 7))) := by
    rw [hF5.get hl2 hS5' 5 (by decide) (by omega), hF5.get hl2 hS5' 6 (by decide) (by omega),
      hF5.get hl2 hS5' 7 (by decide) (by omega), hm, ha, hb]
    exact hdom m a b hmL haN hbN
  have hE5 : s5.reg P.EA = E.eb + P.fE * E.K := by rw [hF5.param (by omega) hl2 hS5' pE, cE]
  refine Terminates.seq' (hAd (r E (P.lv + 5)) (r E (P.lv + 6)) (r E (P.lv + 7)) (r E (P.lv + 0))
      P.EA s5 _ P.fE
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨P.ncl (by omega), P.ncl (by omega), P.ncl (by omega), P.ncl (by omega),
            fun hc => pE (Cl_mono (by omega) hc)⟩)
      hB5 (hctx hF5 hS5').2.2.2.2.2 hdomv P.hfE hpriv hE5) (fun s6 ⟨hB6, hf6⟩ => ?_) le_rfl
  have hF6 : IPF E P.lv _ s s6 := hF5.trans (Fr.ipf hf6 le_rfl [])
  have hF46 : IPF E P.lv [] s4 s6 := ((Fr.ipf hf5 hl1 []).trans (Fr.ipf hf6 le_rfl [])).mono (by simp)
  have hpA6 : s6.reg (r E (P.lv + 11)) = E.eb + fu P.bU P.N m a * E.K := by
    rw [hF46.get hl2 (by simp) 11 (by simp) (by omega), hpA4]
  have hpB6 : s6.reg (r E (P.lv + 12)) = E.eb + fu P.bU P.N (m + 1) b * E.K := by
    rw [hF46.get hl2 (by simp) 12 (by simp) (by omega), hpB4]
  have hE6 : s6.reg P.EA = E.eb + P.fE * E.K := by rw [hF46.param (by omega) hl2 (by simp) pE, hE4]
  have hsP6 : s6.reg (r E (P.lv + 2)) = vP := by
    rw [hF6.get hl2 (by decide) 2 (by decide) (by omega), hsP]
  have h05 : s5.reg (r E (P.lv + 0)) = 0 := by rw [hF5.get hl2 hS5' 0 (by decide) (by omega), h0]
  have hm5 : s5.reg (r E (P.lv + 5)) = m := by rw [hF5.get hl2 hS5' 5 (by decide) (by omega), hm]
  have ha5 : s5.reg (r E (P.lv + 6)) = a := by rw [hF5.get hl2 hS5' 6 (by decide) (by omega), ha]
  have hb5 : s5.reg (r E (P.lv + 7)) = b := by rw [hF5.get hl2 hS5' 7 (by decide) (by omega), hb]
  rw [hsN4] at hB5
  rw [h05, hm5, ha5, hb5] at hB6
  refine Terminates.seq' (kMul hB6 (r E (P.lv + 11)) P.EA (r E (P.lv + 12)) (r E (P.lv + 2))
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨P.ncl40 (by omega), P.pncl40 pE, P.ncl40 (by omega), P.ncl40 (by omega)⟩)
      hfa P.hfE hfb hfaE hfab hpA6 hE6 hpB6) (fun s7 ⟨hB7, hf7⟩ => ?_) le_rfl
  rw [hsP6] at hB7
  have hF7 : IPF E P.lv _ s s7 := hF6.trans (Fr.ipf hf7 hl1 [])
  have hS7 : ∀ k ∈ [9, 10, 11, 10, 9, 10, 12, 10] ++ [] ++ [] ++ [], k < 16 := by decide
  have h17 : s7.reg (r E (P.lv + 1)) = 1 := by rw [hF7.get hl2 hS7 1 (by decide) (by omega), h1]
  have hm7 : s7.reg (r E (P.lv + 5)) = m := by rw [hF7.get hl2 hS7 5 (by decide) (by omega), hm]
  have ha7 : s7.reg (r E (P.lv + 6)) = a := by rw [hF7.get hl2 hS7 6 (by decide) (by omega), ha]
  have hb7 : s7.reg (r E (P.lv + 7)) = b := by rw [hF7.get hl2 hS7 7 (by decide) (by omega), hb]
  have hE7 : s7.reg P.EA = E.eb + P.fE * E.K := by rw [hF7.param (by omega) hl2 hS7 pE, cE]
  refine (hAd (r E (P.lv + 5)) (r E (P.lv + 6)) (r E (P.lv + 7)) (r E (P.lv + 1))
      P.EA s7 _ P.fE
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨P.ncl (by omega), P.ncl (by omega), P.ncl (by omega), P.ncl (by omega),
            fun hc => pE (Cl_mono (by omega) hc)⟩)
      hB7 (hctx hF7 hS7).2.2.2.2.2 (by rw [hm7, ha7, hb7]; exact hdom m a b hmL haN hbN)
      P.hfE hpriv hE7).mono ?_ le_rfl
  rintro s8 ⟨hB8, hf8⟩
  rw [h17, hm7, ha7, hb7, hsN4] at hB8
  have key := step_alg h (fu P.bU P.N m a) (fu P.bU P.N (m + 1) b) P.fE hfaE hfbE hfab
    ((sgn vP : ℤ) : ZMod (2 ^ E.K)) ((sgn (negv vP) : ℤ) : ZMod (2 ^ E.K))
    (((sgn 0 : ℤ) : ZMod (2 ^ E.K)) * F m a b) (((sgn 1 : ℤ) : ZMod (2 ^ E.K)) * F m a b) (F m a b)
    (by rw [sgn_negv]; push_cast; ring) (by simp [sgn]) (by simp [sgn])
  simp only at key
  refine ⟨by rw [← key]; exact hB8, ((hF7.trans (Fr.ipf hf8 le_rfl [])).mono ?_)⟩
  intro k hk; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; omega
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
variable {E : Env}
def cFwd (E : Env) (A N L : ℕ) : ℕ :=
  1 + (1 + (1 + (1 + (L + 1) * ((1 + (1 + (1 + cLevel E A N))) + 2))))
theorem IPA.Lnf (P : IPA E) : P.L + 1 ≤ E.nf := by
  have := P.hblk
  have : P.L + 1 ≤ (P.L + 1) * P.N := Nat.le_mul_of_pos_right _ P.hN
  omega
theorem IPA.Nnf (P : IPA E) : P.N ≤ E.nf := by
  have := P.hblk
  have : P.N ≤ (P.L + 1) * P.N := Nat.le_mul_of_pos_left _ (by omega)
  omega
theorem level_spec (P : IPA E) {C : St NR → Prop} (hC : ∀ s s', C s → Fr E (P.lv + 16) s s' → C s')
    {ad : Adder} {F : ℕ → ℕ → ℕ → ZMod (2 ^ E.K)} {dom : ℕ → ℕ → ℕ → Prop} {priv : ℕ → Prop}
    {A : ℕ} (hAd : AdderOK E C P.lv ad F dom priv A)
    (hdom : ∀ m a b, m < P.L → a < P.N → b < P.N → dom m a b) (hpriv : ¬ priv P.fE)
    {s : St NR} {H : ℕ → ZMod (2 ^ E.K)} (hB : Base E s H) (hc : P.Ctx C s)
    (h0 : s.reg (r E (P.lv + 0)) = 0) (h1 : s.reg (r E (P.lv + 1)) = 1)
    {m vP : ℕ} (hm : s.reg (r E (P.lv + 5)) = m)
    (hsP : s.reg (r E (P.lv + 2)) = vP) (hsN : s.reg (r E (P.lv + 3)) = negv vP) (hmL : m < P.L) :
    Terminates E.x E.w (levelP E.O E.tb E.KR ad P.lv P.NRg P.uB P.EA) s
      (fun s' => Base E s' (lop P.bU P.N F ((sgn vP : ℤ) : ZMod (2 ^ E.K)) m H) ∧
        IPF E P.lv [6, 7, 8, 9, 10, 11, 12] s s') (cLevel E A P.N) := by
  have hl1 := P.hlv1; have hl2 := P.hlv2
  obtain ⟨pN, pL, pU, pE, pZ, pS⟩ := P.p
  have cN := hc.1
  have hS : ∀ k ∈ [6, 7, 8, 9, 10, 11, 12], k < 16 := by decide
  have hnf := nf_lt_w (E := E)
  have hLnf := P.Lnf; have hNnf := P.Nnf
  set σ : ZMod (2 ^ E.K) := ((sgn vP : ℤ) : ZMod (2 ^ E.K))
  refine Terminates.seq' (T_set' hB (.mov (r E (P.lv + 8)) (r E (P.lv + 5))) rfl (P.cl (by omega))
    (hB.2.1 _)) (fun s1 hs1 => ?_) le_rfl
  obtain ⟨rfl, hB1⟩ := hs1
  have hinc : Op.sem E.x E.w (.inc (r E (P.lv + 8))) (CatalyticMatching.Impl.setReg s (r E (P.lv + 8))
      (s.reg (r E (P.lv + 5)))) = CatalyticMatching.Impl.setReg (CatalyticMatching.Impl.setReg s
        (r E (P.lv + 8)) (s.reg (r E (P.lv + 5)))) (r E (P.lv + 8)) (m + 1) := by
    simp only [Op.sem, setReg_reg, ↓reduceIte, hm]
    rw [Nat.mod_eq_of_lt (by omega)]
  refine Terminates.seq' (T_set' hB1 _ hinc (P.cl (by omega)) (by omega)) (fun s2 hs2 => ?_) le_rfl
  obtain ⟨rfl, hB2⟩ := hs2
  refine Terminates.seq' (T_set' hB2 (.clr (r E (P.lv + 6))) rfl (P.cl (by omega)) (by positivity))
    (fun s3 hs3 => ?_) le_rfl
  obtain ⟨rfl, hB3⟩ := hs3
  have hF3 : IPF E P.lv [6, 7, 8, 9, 10, 11, 12] s _ :=
    (((IPF.setReg (lv := P.lv) (k := 8) (s := s) (s.reg (r E (P.lv + 5)))).trans
      (IPF.setReg (k := 8) (m + 1))).trans (IPF.setReg (k := 6) 0)).mono (by simp)
  have hctx : ∀ {s' : St NR}, IPF E P.lv [6, 7, 8, 9, 10, 11, 12] s s' → P.Ctx C s' :=
    fun hF => IPA.ctx_of hC hc (hF.fr (by omega) hl2 hS)
  have hget : ∀ {s' : St NR}, IPF E P.lv [6, 7, 8, 9, 10, 11, 12] s s' → ∀ k, k ∉ [6, 7, 8, 9, 10, 11, 12] → k < 16 →
      s'.reg (r E (P.lv + k)) = s.reg (r E (P.lv + k)) := fun hF k hk hk16 => hF.get hl2 hS k hk hk16
  have key := forUpE (x := E.x) (w := E.w) (i := r E (P.lv + 6)) (n := P.NRg)
    (body := .seq (.op (.clr (r E (P.lv + 7)))) (forUp (r E (P.lv + 7)) P.NRg
      (stepP E.O E.tb E.KR ad P.lv P.NRg P.uB P.EA)))
    (fun k s' => Base E s' (lopP P.bU P.N F σ m H k 0) ∧ IPF E P.lv [6, 7, 8, 9, 10, 11, 12] s s' ∧
      s'.reg (r E (P.lv + 8)) = m + 1) P.N (1 + (P.N + 1) * (cStep E A + 2)) (by omega)
    (P.pne pN (by omega)).symm
    (by
      intro k s' hk ⟨hBk, hFk, h8k⟩ hik hnk
      refine Terminates.seq (T_set' hBk (.clr (r E (P.lv + 7))) rfl (P.cl (by omega)) (by positivity))
        (fun t1 ht1 => ?_)
      obtain ⟨rfl, hBt1⟩ := ht1
      have hFt1 : IPF E P.lv [6, 7, 8, 9, 10, 11, 12] s _ := (hFk.trans (IPF.setReg (k := 7) 0)).mono (by simp)
      have key2 := forUpE (x := E.x) (w := E.w) (i := r E (P.lv + 7)) (n := P.NRg)
        (body := stepP E.O E.tb E.KR ad P.lv P.NRg P.uB P.EA)
        (fun j s'' => Base E s'' (lopP P.bU P.N F σ m H k j) ∧
          IPF E P.lv [6, 7, 8, 9, 10, 11, 12] s s'' ∧ s''.reg (r E (P.lv + 8)) = m + 1 ∧
          s''.reg (r E (P.lv + 6)) = k) P.N (cStep E A) (by omega) (P.pne pN (by omega)).symm
        (by
          intro j s'' hj ⟨hBj, hFj, h8j, h6j⟩ hij hnj
          have hst := step_spec P hC hAd hdom hpriv hBj (hctx hFj)
            (by rw [hget hFj 0 (by decide) (by omega), h0]) (by rw [hget hFj 1 (by decide) (by omega), h1])
            (m := m) (a := k) (b := j) (vP := vP)
            (by rw [hget hFj 5 (by decide) (by omega), hm]) h8j h6j hij
            (by rw [hget hFj 2 (by decide) (by omega), hsP])
            (by rw [hget hFj 3 (by decide) (by omega), hsN]) hmL hk hj
          refine hst.mono ?_ le_rfl
          rintro u ⟨hBu, hFu⟩
          have hSu : ∀ k ∈ [9, 10, 11, 12], k < 16 := by decide
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
          · refine Base.setReg le_rfl ?_ (P.cl (by omega)) (by omega)
            rw [lopP_step _ _ _ _ _ hk hj]; exact hBu
          · exact ((hFj.trans hFu).trans (IPF.setReg (k := 7) (j + 1))).mono (by simp)
          · rw [setReg_reg, if_neg (P.ne (by omega) (by omega) (by omega)),
              hFu.get hl2 hSu 8 (by decide) (by omega), h8j]
          · rw [setReg_reg, if_neg (P.ne (by omega) (by omega) (by omega)),
              hFu.get hl2 hSu 6 (by decide) (by omega), h6j]
          · rw [hFu.get hl2 hSu 7 (by decide) (by omega), hij]
          · rw [hFu.param (by omega) hl2 hSu pN, hnj])
      refine (key2 _ ⟨hBt1, hFt1, by rw [setReg_reg, if_neg (P.ne (by omega) (by omega) (by omega)), h8k],
          by rw [setReg_reg, if_neg (P.ne (by omega) (by omega) (by omega)), hik]⟩
          (by simp) (by rw [setReg_reg, if_neg (P.pne pN (by omega))]; exact hnk)).mono ?_ le_rfl
      rintro u ⟨⟨hBu, hFu, h8u, h6u⟩, -, hnu⟩
      refine ⟨⟨?_, ?_, ?_⟩, h6u, hnu⟩
      · refine Base.setReg le_rfl ?_ (P.cl (by omega)) (by omega)
        rw [← lopP_next _ _ _ _ hk]; exact hBu
      · exact (hFu.trans (IPF.setReg (k := 6) (k + 1))).mono (by simp)
      · rw [setReg_reg, if_neg (P.ne (by omega) (by omega) (by omega)), h8u])
  refine (key _ ⟨by rw [lopP_zero]; exact hB3, hF3, by simp [P.ne (show 8 < 16 by omega) (show 6 < 16 by omega) (by omega)]⟩
      (by simp) (by rw [setReg_reg, if_neg (P.pne pN (by omega)), setReg_reg,
        if_neg (P.pne pN (by omega)), setReg_reg, if_neg (P.pne pN (by omega)), cN])).mono ?_ ?_
  · rintro u ⟨⟨hBu, hFu, -⟩, -, -⟩
    exact ⟨by rw [← lopP_full]; exact hBu, hFu⟩
  · exact le_rfl
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
variable {E : Env}
def cInj (E : Env) : ℕ := cAd E + (cAd E + Ku E)
def cRead (E : Env) : ℕ := 1 + (Ku E + (Ku E + (Ku E + Ku E)))
def cIP (E : Env) (A N L : ℕ) : ℕ :=
  1 + (1 + (1 + (3 + (cInj E + (cFwd E A N L + (cRead E + (cFwd E A N L + (cInj E +
    (cFwd E A N L + (cRead E + cFwd E A N L))))))))))
theorem negv_zero : negv 0 = 1 := rfl
theorem negv_one : negv 1 = 0 := rfl
theorem fwd_spec (P : IPA E) {C : St NR → Prop} (hC : ∀ s s', C s → Fr E (P.lv + 16) s s' → C s')
    {ad : Adder} {F : ℕ → ℕ → ℕ → ZMod (2 ^ E.K)} {dom : ℕ → ℕ → ℕ → Prop} {priv : ℕ → Prop}
    {A : ℕ} (hAd : AdderOK E C P.lv ad F dom priv A)
    (hdom : ∀ m a b, m < P.L → a < P.N → b < P.N → dom m a b) (hpriv : ¬ priv P.fE)
    {s : St NR} {h : ℕ → ZMod (2 ^ E.K)} (hB : Base E s h) (hc : P.Ctx C s)
    (h0 : s.reg (r E (P.lv + 0)) = 0) (h1 : s.reg (r E (P.lv + 1)) = 1) :
    Terminates E.x E.w (fwdP E.O E.tb E.KR ad P.lv P.NRg P.LRg P.uB P.EA) s
      (fun s' => Base E s' (fwdS P.bU P.N P.L F h P.L) ∧
        IPF E P.lv [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] s s') (cFwd E A P.N P.L) := by
  have hl1 := P.hlv1; have hl2 := P.hlv2
  obtain ⟨pN, pL, pU, pE, pZ, pS⟩ := P.p
  have cL := hc.2.1
  have hS : ∀ k ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], k < 16 := by decide
  have hnf := nf_lt_w (E := E)
  have hLnf := P.Lnf
  have h16 := two_pow_w (E := E)
  refine Terminates.seq' (T_set' hB (.clr (r E (P.lv + 2))) rfl (P.cl (by omega)) (by omega))
    (fun s1 hs1 => ?_) le_rfl
  obtain ⟨rfl, hB1⟩ := hs1
  refine Terminates.seq' (T_set' hB1 (.clr (r E (P.lv + 3))) rfl (P.cl (by omega)) (by omega))
    (fun s2 hs2 => ?_) le_rfl
  obtain ⟨rfl, hB2⟩ := hs2
  refine Terminates.seq' (T_set' hB2 (.inc (r E (P.lv + 3))) (v := 1) (by
      simp only [Op.sem, setReg_reg, ↓reduceIte, zero_add]; rw [Nat.mod_eq_of_lt (by omega)])
    (P.cl (by omega)) (by omega)) (fun s3 hs3 => ?_) le_rfl
  obtain ⟨rfl, hB3⟩ := hs3
  refine Terminates.seq' (T_set' hB3 (.clr (r E (P.lv + 4))) rfl (P.cl (by omega)) (by omega))
    (fun s4 hs4 => ?_) le_rfl
  obtain ⟨rfl, hB4⟩ := hs4
  have hF4 : IPF E P.lv [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] s _ :=
    ((((IPF.setReg (lv := P.lv) (k := 2) (s := s) 0).trans (IPF.setReg (k := 3) 0)).trans
      (IPF.setReg (k := 3) 1)).trans (IPF.setReg (k := 4) 0)).mono (by simp)
  have hctx : ∀ {s' : St NR}, IPF E P.lv [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] s s' → P.Ctx C s' :=
    fun hF => IPA.ctx_of hC hc (hF.fr (by omega) hl2 hS)
  have key := forUpE (x := E.x) (w := E.w) (i := r E (P.lv + 4)) (n := P.LRg)
    (body := .seq (.op (.mov (r E (P.lv + 5)) P.LRg)) (.seq (.op (.dec (r E (P.lv + 5))))
      (.seq (.op (.sub (r E (P.lv + 5)) (r E (P.lv + 4))))
        (levelP E.O E.tb E.KR ad P.lv P.NRg P.uB P.EA))))
    (fun k s' => Base E s' (fwdS P.bU P.N P.L F h k) ∧
      IPF E P.lv [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] s s' ∧
      s'.reg (r E (P.lv + 2)) = 0 ∧ s'.reg (r E (P.lv + 3)) = 1) P.L
    (1 + (1 + (1 + cLevel E A P.N))) (by omega) (P.pne pL (by omega)).symm
    (by
      intro k s' hk ⟨hBk, hFk, h2k, h3k⟩ hik hnk
      refine Terminates.seq (T_set' hBk (.mov (r E (P.lv + 5)) P.LRg) rfl (P.cl (by omega))
        (hBk.2.1 _)) (fun u1 hu1 => ?_)
      obtain ⟨e1, hBu1⟩ := hu1
      refine Terminates.seq (T_set' hBu1 (.dec (r E (P.lv + 5))) rfl (P.cl (by omega))
        (lt_of_le_of_lt (Nat.sub_le _ _) (hBu1.2.1 _))) (fun u2 hu2 => ?_)
      obtain ⟨e2, hBu2⟩ := hu2
      refine Terminates.seq (T_set' hBu2 (.sub (r E (P.lv + 5)) (r E (P.lv + 4))) rfl
        (P.cl (by omega)) (lt_of_le_of_lt (Nat.sub_le _ _) (hBu2.2.1 _))) (fun u3 hu3 => ?_)
      obtain ⟨e3, hBu3⟩ := hu3
      have hFu3 : IPF E P.lv [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] s u3 :=
        (((hFk.trans (IPF.of_eq e1)).trans (IPF.of_eq e2)).trans (IPF.of_eq e3)).mono (by simp)
      have n45 := P.ne (a := 4) (b := 5) (by omega) (by omega) (by omega)
      have n25 := P.ne (a := 2) (b := 5) (by omega) (by omega) (by omega)
      have n35 := P.ne (a := 3) (b := 5) (by omega) (by omega) (by omega)
      have hnk' : s'.reg P.LRg = P.L := hnk
      have hlev := level_spec P hC hAd hdom hpriv hBu3 (hctx hFu3)
        (by rw [hFu3.get hl2 hS 0 (by decide) (by omega), h0])
        (by rw [hFu3.get hl2 hS 1 (by decide) (by omega), h1])
        (m := P.L - 1 - k) (vP := 0)
        (by rw [e3, e2, e1]; simp [setReg_reg, n45, hik, hnk'])
        (by rw [e3, e2, e1]; simp [setReg_reg, n25, h2k])
        (by rw [e3, e2, e1]; simp [setReg_reg, n35, h3k, negv_zero]) (by omega)
      refine hlev.mono ?_ le_rfl
      rintro u ⟨hBu, hFu⟩
      have hSl : ∀ k ∈ [6, 7, 8, 9, 10, 11, 12], k < 16 := by decide
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · refine Base.setReg le_rfl ?_ (P.cl (by omega)) (by omega)
        rw [fwdS_succ, ← sgn_cast_zero (E := E)]; exact hBu
      · exact ((hFu3.trans hFu).trans (IPF.setReg (k := 4) (k + 1))).mono (by simp)
      · rw [setReg_reg, if_neg (P.ne (by omega) (by omega) (by omega)),
          hFu.get hl2 hSl 2 (by decide) (by omega)]; rw [e3, e2, e1]; simp [setReg_reg, n25, h2k]
      · rw [setReg_reg, if_neg (P.ne (by omega) (by omega) (by omega)),
          hFu.get hl2 hSl 3 (by decide) (by omega)]; rw [e3, e2, e1]; simp [setReg_reg, n35, h3k]
      · rw [hFu.get hl2 hSl 4 (by decide) (by omega)]
        rw [e3, e2, e1]; simp [setReg_reg, n45, hik]
      · rw [hFu.param (by omega) hl2 hSl pL]
        rw [e3, e2, e1]; simp [setReg_reg, P.pne pL (show 5 < 16 by omega), hnk'])
  refine (key _ ⟨hB4, hF4, by simp [setReg_reg, P.ne (show 2 < 16 by omega) (show 4 < 16 by omega) (by omega),
        P.ne (show 2 < 16 by omega) (show 3 < 16 by omega) (by omega)],
      by simp [setReg_reg, P.ne (show 3 < 16 by omega) (show 4 < 16 by omega) (by omega)]⟩
      (by simp) (by simp [setReg_reg, P.pne pL (show 4 < 16 by omega),
        P.pne pL (show 3 < 16 by omega), P.pne pL (show 2 < 16 by omega), cL])).mono ?_ ?_
  · rintro u ⟨⟨hBu, hFu, -⟩, -, -⟩; exact ⟨hBu, hFu⟩
  · exact le_rfl
theorem bwd_spec (P : IPA E) {C : St NR → Prop} (hC : ∀ s s', C s → Fr E (P.lv + 16) s s' → C s')
    {ad : Adder} {F : ℕ → ℕ → ℕ → ZMod (2 ^ E.K)} {dom : ℕ → ℕ → ℕ → Prop} {priv : ℕ → Prop}
    {A : ℕ} (hAd : AdderOK E C P.lv ad F dom priv A)
    (hdom : ∀ m a b, m < P.L → a < P.N → b < P.N → dom m a b) (hpriv : ¬ priv P.fE)
    {s : St NR} {h : ℕ → ZMod (2 ^ E.K)} (hB : Base E s h) (hc : P.Ctx C s)
    (h0 : s.reg (r E (P.lv + 0)) = 0) (h1 : s.reg (r E (P.lv + 1)) = 1) :
    Terminates E.x E.w (bwdP E.O E.tb E.KR ad P.lv P.NRg P.LRg P.uB P.EA) s
      (fun s' => Base E s' (bwdS P.bU P.N F h P.L) ∧
        IPF E P.lv [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] s s') (cFwd E A P.N P.L) := by
  have hl1 := P.hlv1; have hl2 := P.hlv2
  obtain ⟨pN, pL, pU, pE, pZ, pS⟩ := P.p
  have cL := hc.2.1
  have hS : ∀ k ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], k < 16 := by decide
  have hnf := nf_lt_w (E := E)
  have hLnf := P.Lnf
  have h16 := two_pow_w (E := E)
  refine Terminates.seq' (T_set' hB (.clr (r E (P.lv + 2))) rfl (P.cl (by omega)) (by omega))
    (fun s1 hs1 => ?_) le_rfl
  obtain ⟨rfl, hB1⟩ := hs1
  refine Terminates.seq' (T_set' hB1 (.inc (r E (P.lv + 2))) (v := 1) (by
      simp only [Op.sem, setReg_reg, ↓reduceIte, zero_add]; rw [Nat.mod_eq_of_lt (by omega)])
    (P.cl (by omega)) (by omega)) (fun s2 hs2 => ?_) le_rfl
  obtain ⟨rfl, hB2⟩ := hs2
  refine Terminates.seq' (T_set' hB2 (.clr (r E (P.lv + 3))) rfl (P.cl (by omega)) (by omega))
    (fun s3 hs3 => ?_) le_rfl
  obtain ⟨rfl, hB3⟩ := hs3
  refine Terminates.seq' (T_set' hB3 (.clr (r E (P.lv + 4))) rfl (P.cl (by omega)) (by omega))
    (fun s4 hs4 => ?_) le_rfl
  obtain ⟨rfl, hB4⟩ := hs4
  have hF4 : IPF E P.lv [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] s _ :=
    ((((IPF.setReg (lv := P.lv) (k := 2) (s := s) 0).trans (IPF.setReg (k := 2) 1)).trans
      (IPF.setReg (k := 3) 0)).trans (IPF.setReg (k := 4) 0)).mono (by simp)
  have hctx : ∀ {s' : St NR}, IPF E P.lv [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] s s' → P.Ctx C s' :=
    fun hF => IPA.ctx_of hC hc (hF.fr (by omega) hl2 hS)
  have key := forUpE (x := E.x) (w := E.w) (i := r E (P.lv + 4)) (n := P.LRg)
    (body := .seq (.op (.mov (r E (P.lv + 5)) (r E (P.lv + 4))))
        (levelP E.O E.tb E.KR ad P.lv P.NRg P.uB P.EA))
    (fun k s' => Base E s' (bwdS P.bU P.N F h k) ∧
      IPF E P.lv [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] s s' ∧
      s'.reg (r E (P.lv + 2)) = 1 ∧ s'.reg (r E (P.lv + 3)) = 0) P.L
    (1 + cLevel E A P.N) (by omega) (P.pne pL (by omega)).symm
    (by
      intro k s' hk ⟨hBk, hFk, h2k, h3k⟩ hik hnk
      refine Terminates.seq (T_set' hBk (.mov (r E (P.lv + 5)) (r E (P.lv + 4))) rfl (P.cl (by omega))
        (hBk.2.1 _)) (fun u1 hu1 => ?_)
      obtain ⟨e1, hBu1⟩ := hu1
      have hFu1 : IPF E P.lv [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] s u1 :=
        (hFk.trans (IPF.of_eq e1)).mono (by simp)
      have n45 := P.ne (a := 4) (b := 5) (by omega) (by omega) (by omega)
      have n25 := P.ne (a := 2) (b := 5) (by omega) (by omega) (by omega)
      have n35 := P.ne (a := 3) (b := 5) (by omega) (by omega) (by omega)
      have hnk' : s'.reg P.LRg = P.L := hnk
      have hlev := level_spec P hC hAd hdom hpriv hBu1 (hctx hFu1)
        (by rw [hFu1.get hl2 hS 0 (by decide) (by omega), h0])
        (by rw [hFu1.get hl2 hS 1 (by decide) (by omega), h1])
        (m := k) (vP := 1)
        (by rw [e1]; simp [setReg_reg, hik])
        (by rw [e1]; simp [setReg_reg, n25, h2k]) (by rw [e1]; simp [setReg_reg, n35, h3k, negv_one]) (by omega)
      refine hlev.mono ?_ le_rfl
      rintro u ⟨hBu, hFu⟩
      have hSl : ∀ k ∈ [6, 7, 8, 9, 10, 11, 12], k < 16 := by decide
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · refine Base.setReg le_rfl ?_ (P.cl (by omega)) (by omega)
        rw [bwdS_succ, ← sgn_cast_one (E := E)]; exact hBu
      · exact ((hFu1.trans hFu).trans (IPF.setReg (k := 4) (k + 1))).mono (by simp)
      · rw [setReg_reg, if_neg (P.ne (by omega) (by omega) (by omega)),
          hFu.get hl2 hSl 2 (by decide) (by omega)]; rw [e1]; simp [setReg_reg, n25, h2k]
      · rw [setReg_reg, if_neg (P.ne (by omega) (by omega) (by omega)),
          hFu.get hl2 hSl 3 (by decide) (by omega)]; rw [e1]; simp [setReg_reg, n35, h3k]
      · rw [hFu.get hl2 hSl 4 (by decide) (by omega)]
        rw [e1]; simp [setReg_reg, n45, hik]
      · rw [hFu.param (by omega) hl2 hSl pL]
        rw [e1]; simp [setReg_reg, P.pne pL (show 5 < 16 by omega), hnk'])
  refine (key _ ⟨hB4, hF4, by simp [setReg_reg, P.ne (show 2 < 16 by omega) (show 4 < 16 by omega) (by omega),
        P.ne (show 2 < 16 by omega) (show 3 < 16 by omega) (by omega)],
      by simp [setReg_reg, P.ne (show 3 < 16 by omega) (show 4 < 16 by omega) (by omega)]⟩
      (by simp) (by simp [setReg_reg, P.pne pL (show 4 < 16 by omega),
        P.pne pL (show 3 < 16 by omega), P.pne pL (show 2 < 16 by omega), cL])).mono ?_ ?_
  · rintro u ⟨⟨hBu, hFu, -⟩, -, -⟩; exact ⟨hBu, hFu⟩
  · exact Nat.mul_le_mul_left _ (by omega)
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
variable {E : Env}
theorem inj_spec (P : IPA E) {C : St NR → Prop} {s : St NR} {h : ℕ → ZMod (2 ^ E.K)}
    (hB : Base E s h) (hc : P.Ctx C s)
    (h0 : s.reg (r E (P.lv + 0)) = 0) (h1 : s.reg (r E (P.lv + 1)) = 1)
    (sgr : Reg) (hsg0 : ¬ Cl E P.lv sgr) (hsg2 : ∀ k ∈ [9, 10, 12], sgr ≠ r E (P.lv + k)) :
    Terminates E.x E.w (injP E.O E.tb E.KR P.lv P.NRg P.LRg P.uB sgr) s
      (fun s' => Base E s' (inj P.bU P.N P.L h ((sgn (s.reg sgr) : ℤ) : ZMod (2 ^ E.K))) ∧
        IPF E P.lv [9, 10, 12] s s') (cInj E) := by
  have hl1 := P.hlv1; have hl2 := P.hlv2
  have hsg : ¬ Cl E 40 sgr := fun h => hsg0 (Cl_mono hl1 h)
  obtain ⟨pN, pL, pU, pE, pZ, pS⟩ := P.p
  obtain ⟨cN, cL, cU, cE, cZ, cC⟩ := hc
  have hnf := nf_lt_w (E := E)
  have hLnf := P.Lnf
  have hfL := fu_lt P (m := P.L) (a := 0) le_rfl P.hN
  have h16 := two_pow_w (E := E)
  refine Terminates.seq' ((idxM_spec hB (dst := r E (P.lv + 9)) (a := r E (P.lv + 0))
      (m := P.LRg) (n := P.NRg) (t := r E (P.lv + 10)) (P.cl (by omega)) (P.cl (by omega))
      (P.ne (by omega) (by omega) (by omega)) (P.pne pL (by omega)).symm
      (P.pne pL (by omega)).symm (P.pne pN (by omega)).symm (P.pne pN (by omega)).symm
      (by rw [h0, cL, cN]; unfold fu at hfL; omega)).mono (fun _ h => h)
      (show _ ≤ cAd E by rw [cL]; unfold cAd; omega)) (fun s1 ⟨hB1, hv1, hf1⟩ => ?_) le_rfl
  have hF1 : IPF E P.lv [9, 10] s s1 := IPF.two hf1
  rw [h0, cL, cN] at hv1
  refine Terminates.seq' ((addrM_spec hB1 (dst := r E (P.lv + 12)) (base := P.uB)
      (idx := r E (P.lv + 9)) (t := r E (P.lv + 10)) (P.cl (by omega)) (P.cl (by omega))
      (P.ne (by omega) (by omega) (by omega)) (P.ne (by omega) (by omega) (by omega))
      (P.ne (by omega) (by omega) (by omega)) (P.pne pU (by omega)).symm
      (by rw [hv1, hF1.param (by omega) hl2 (by decide) pU, cU]
          have e : E.eb + P.bU * E.K + (0 + P.L * P.N) * E.K = E.eb + fu P.bU P.N P.L 0 * E.K := by
            unfold fu; ring
          rw [e]; exact addr_lt_w hfL)).mono
      (fun _ h => h) (show _ ≤ cAd E by rw [hv1]; unfold cAd; unfold fu at hfL; omega))
      (fun s2 ⟨hB2, hv2, hf2⟩ => ?_) le_rfl
  have hF2 : IPF E P.lv [9, 10, 12, 10] s s2 := hF1.trans (IPF.two hf2)
  rw [hv1, hF1.param (by omega) hl2 (by decide) pU, cU] at hv2
  have hS2 : ∀ k ∈ [9, 10, 12, 10], k < 16 := by decide
  have hsg2' : s2.reg sgr = s.reg sgr := by
    apply hF2 sgr hsg0
    intro k hk; exact hsg2 k (by simp at hk ⊢; omega)
  refine (kAdd hB2 (r E (P.lv + 12)) sgr (r E (P.lv + 1)) (r E (P.lv + 0))
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨P.ncl40 (by omega), hsg, P.ncl40 (by omega), P.ncl40 (by omega)⟩)
      hfL (by rw [hv2]; unfold fu; ring)
      (by rw [hF2.get hl2 hS2 1 (by decide) (by omega), h1]; omega)).mono ?_ ?_
  · rintro s3 ⟨hB3, hf3⟩
    refine ⟨?_, ((hF2.trans (Fr.ipf hf3 hl1 [])).mono (by simp))⟩
    rw [hsg2', hF2.get hl2 hS2 1 (by decide) (by omega), hF2.get hl2 hS2 0 (by decide) (by omega),
      h0, h1] at hB3
    have e : ((sgn (s.reg sgr) * ((1 : ℕ) : ℤ) * 2 ^ (0 : ℕ) : ℤ) : ZMod (2 ^ E.K)) =
        ((sgn (s.reg sgr) : ℤ) : ZMod (2 ^ E.K)) := by push_cast; ring
    rw [e] at hB3; exact hB3
  · exact le_rfl
theorem read_spec (P : IPA E) {C : St NR → Prop} {s : St NR} {h : ℕ → ZMod (2 ^ E.K)}
    (hB : Base E s h) (hc : P.Ctx C s)
    (h0 : s.reg (r E (P.lv + 0)) = 0) (h1 : s.reg (r E (P.lv + 1)) = 1)
    (τ τn : Reg) (hτ : ¬ Cl E 40 τ) (hτn : ¬ Cl E 40 τn) (hτ11 : τ ≠ r E (P.lv + 11))
    (hτn11 : τn ≠ r E (P.lv + 11))
    (hsgn : ((sgn (s.reg τn) : ℤ) : ZMod (2 ^ E.K)) = -((sgn (s.reg τ) : ℤ) : ZMod (2 ^ E.K))) :
    Terminates E.x E.w (readP E.O E.tb E.KR P.lv P.uB P.EA P.ZA τ τn) s
      (fun s' => Base E s' (Function.update h P.fZ (h P.fZ +
          ((sgn (s.reg τ) : ℤ) : ZMod (2 ^ E.K)) * h (fu P.bU P.N 0 0))) ∧
        IPF E P.lv [11] s s') (cRead E) := by
  have hl1 := P.hlv1; have hl2 := P.hlv2
  obtain ⟨pN, pL, pU, pE, pZ, pS⟩ := P.p
  obtain ⟨cN, cL, cU, cE, cZ, cC⟩ := hc
  have h16 := two_pow_w (E := E)
  have hf0 := fu_lt P (m := 0) (a := 0) (by omega) P.hN
  have hZE : P.fZ ≠ P.fE := P.hEZ.symm
  have hZ0 : P.fZ ≠ fu P.bU P.N 0 0 := (fu_ne_out P (by omega) P.hN P.hZo).symm
  have hE0 : fu P.bU P.N 0 0 ≠ P.fE := fu_ne_out P (by omega) P.hN P.hEo
  refine Terminates.seq' (T_set' hB (.mov (r E (P.lv + 11)) P.uB) rfl (P.cl (by omega)) (hB.2.1 _))
    (fun s1 hs1 => ?_) le_rfl
  obtain ⟨e1, hB1⟩ := hs1
  have hF1 : IPF E P.lv [11] s s1 := IPF.of_eq e1
  have hS1 : ∀ k ∈ [11], k < 16 := by decide
  have hp1 : s1.reg (r E (P.lv + 11)) = E.eb + fu P.bU P.N 0 0 * E.K := by
    rw [e1]; simp [setReg_reg, cU, fu]
  have hZ1 : s1.reg P.ZA = E.eb + P.fZ * E.K := by rw [hF1.param (by omega) hl2 hS1 pZ, cZ]
  have hE1 : s1.reg P.EA = E.eb + P.fE * E.K := by rw [hF1.param (by omega) hl2 hS1 pE, cE]
  have hτ1 : s1.reg τ = s.reg τ := by rw [e1, setReg_reg, if_neg hτ11]
  have hτn1 : s1.reg τn = s.reg τn := by rw [e1, setReg_reg, if_neg hτn11]
  have h01 : s1.reg (r E (P.lv + 0)) = 0 := by rw [hF1.get hl2 hS1 0 (by decide) (by omega), h0]
  have h11 : s1.reg (r E (P.lv + 1)) = 1 := by rw [hF1.get hl2 hS1 1 (by decide) (by omega), h1]
  have hregs : ∀ (a b : Reg), ¬ Cl E 40 a → ¬ Cl E 40 b →
      ∀ q ∈ [P.ZA, P.EA, a, b], ¬ Cl E 40 q := by
    intro a b ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨P.pncl40 pZ, P.pncl40 pE, ha, hb⟩
  refine Terminates.seq' (kMul hB1 P.ZA P.EA (r E (P.lv + 11)) τn (hregs _ _ (P.ncl40 (by omega)) hτn)
      P.hfZ P.hfE hf0 hZE hZ0 hZ1 hE1 hp1) (fun s2 hs2 => ?_) le_rfl
  obtain ⟨hB2, hf2⟩ := hs2
  have g2 : ∀ q, ¬ Cl E 40 q → s2.reg q = s1.reg q := hf2
  refine Terminates.seq' (kAdd hB2 P.EA (r E (P.lv + 0)) (r E (P.lv + 1)) (r E (P.lv + 0))
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨P.pncl40 pE, P.ncl40 (by omega), P.ncl40 (by omega), P.ncl40 (by omega)⟩)
      P.hfE (by rw [g2 _ (P.pncl40 pE), hE1]) (by rw [g2 _ (P.ncl40 (by omega)), h11]; omega))
    (fun s3 hs3 => ?_) le_rfl
  obtain ⟨hB3, hf3⟩ := hs3
  have g3 : ∀ q, ¬ Cl E 40 q → s3.reg q = s1.reg q := fun q hq => (hf3 q hq).trans (g2 q hq)
  refine Terminates.seq' (kMul hB3 P.ZA P.EA (r E (P.lv + 11)) τ (hregs _ _ (P.ncl40 (by omega)) hτ)
      P.hfZ P.hfE hf0 hZE hZ0 (by rw [g3 _ (P.pncl40 pZ), hZ1]) (by rw [g3 _ (P.pncl40 pE), hE1])
      (by rw [g3 _ (P.ncl40 (by omega)), hp1])) (fun s4 hs4 => ?_) le_rfl
  obtain ⟨hB4, hf4⟩ := hs4
  have g4 : ∀ q, ¬ Cl E 40 q → s4.reg q = s1.reg q := fun q hq => (hf4 q hq).trans (g3 q hq)
  refine (kAdd hB4 P.EA (r E (P.lv + 1)) (r E (P.lv + 1)) (r E (P.lv + 0))
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨P.pncl40 pE, P.ncl40 (by omega), P.ncl40 (by omega), P.ncl40 (by omega)⟩)
      P.hfE (by rw [g4 _ (P.pncl40 pE), hE1]) (by rw [g4 _ (P.ncl40 (by omega)), h11]; omega)).mono
    ?_ le_rfl
  rintro s5 ⟨hB5, hf5⟩
  refine ⟨?_, (hF1.trans (Fr.ipf (fun q hq => (hf5 q hq).trans (g4 q hq)) hl1 [])).mono (by simp)⟩
  rw [g4 _ (P.ncl40 (by omega)), g4 _ (P.ncl40 (by omega)), h01, h11, g3 _ hτ, hτ1] at hB5
  rw [g2 _ (P.ncl40 (by omega)), g2 _ (P.ncl40 (by omega)), h01, h11] at hB5
  rw [hτn1, hsgn] at hB5
  have key := step_alg h P.fZ (fu P.bU P.N 0 0) P.fE hZE hE0 hZ0
    ((sgn (s.reg τ) : ℤ) : ZMod (2 ^ E.K)) (-((sgn (s.reg τ) : ℤ) : ZMod (2 ^ E.K)))
    (((sgn 0 * ((1 : ℕ) : ℤ) * 2 ^ (0 : ℕ) : ℤ)) : ZMod (2 ^ E.K))
    (((sgn 1 * ((1 : ℕ) : ℤ) * 2 ^ (0 : ℕ) : ℤ)) : ZMod (2 ^ E.K)) 1 rfl
    (by simp [sgn]) (by simp [sgn])
  simp only [mul_one] at key
  rw [← key]; exact hB5
theorem ip_spec (P : IPA E) {C : St NR → Prop} (hC : ∀ s s', C s → Fr E (P.lv + 16) s s' → C s')
    {ad : Adder} {F : ℕ → ℕ → ℕ → ZMod (2 ^ E.K)} {dom : ℕ → ℕ → ℕ → Prop} {priv : ℕ → Prop}
    {A : ℕ} (hAd : AdderOK E C P.lv ad F dom priv A)
    (hdom : ∀ m a b, m < P.L → a < P.N → b < P.N → dom m a b) (hpriv : ¬ priv P.fE)
    {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} (hB : Base E s g) (hc : P.Ctx C s) :
    Terminates E.x E.w (ipP E.O E.tb E.KR ad P.lv P.NRg P.LRg P.uB P.EA P.ZA P.sg) s
      (fun s' => Base E s' (Function.update g P.fZ (g P.fZ +
          ((sgn (s.reg P.sg) : ℤ) : ZMod (2 ^ E.K)) * iprod F P.N e0 0 P.L 0)) ∧
        Fr E (P.lv + 16) s s') (cIP E A P.N P.L) := by
  have hl1 := P.hlv1; have hl2 := P.hlv2
  obtain ⟨pN, pL, pU, pE, pZ, pS⟩ := P.p
  have h16 := two_pow_w (E := E)
  set σv := s.reg P.sg
  set σ : ZMod (2 ^ E.K) := ((sgn σv : ℤ) : ZMod (2 ^ E.K))
  refine Terminates.seq' (T_set' hB (.clr (r E (P.lv + 0))) rfl (P.cl (by omega)) (by omega))
    (fun s1 hs1 => ?_) le_rfl
  obtain ⟨e1, hB1⟩ := hs1
  refine Terminates.seq' (T_set' hB1 (.clr (r E (P.lv + 1))) rfl (P.cl (by omega)) (by omega))
    (fun s2 hs2 => ?_) le_rfl
  obtain ⟨e2, hB2⟩ := hs2
  refine Terminates.seq' (T_set' hB2 (.inc (r E (P.lv + 1))) (v := 1) (by
      rw [e2]; simp only [Op.sem, setReg_reg, ↓reduceIte, zero_add]; rw [Nat.mod_eq_of_lt (by omega)])
    (P.cl (by omega)) (by omega)) (fun s3 hs3 => ?_) le_rfl
  obtain ⟨e3, hB3⟩ := hs3
  refine Terminates.seq' (negM_spec hB3 (dst := r E (P.lv + 13)) (a := P.sg) (P.cl (by omega)))
    (fun s4 hs4 => ?_) le_rfl
  obtain ⟨hB4, h13, hf4⟩ := hs4
  have hF4 : IPF E P.lv [0, 1, 1, 13] s s4 :=
    ((IPF.of_eq e1).trans (IPF.of_eq e2)).trans ((IPF.of_eq e3).trans
      (fun q _ hq => hf4 q (hq 13 (by simp))))
  have hS4 : ∀ k ∈ [0, 1, 1, 13], k < 16 := by decide
  have hsg3 : s3.reg P.sg = σv := by
    rw [e3, e2, e1, setReg_reg, if_neg (P.pne pS (by omega)), setReg_reg, if_neg (P.pne pS (by omega)),
      setReg_reg, if_neg (P.pne pS (by omega))]
  rw [hsg3] at h13
  have h04 : s4.reg (r E (P.lv + 0)) = 0 := by
    rw [hf4 _ (P.ne (by omega) (by omega) (by omega)), e3, e2, e1, setReg_reg,
      if_neg (P.ne (by omega) (by omega) (by omega)), setReg_reg,
      if_neg (P.ne (by omega) (by omega) (by omega)), setReg_reg, if_pos rfl]
  have h14 : s4.reg (r E (P.lv + 1)) = 1 := by
    rw [hf4 _ (P.ne (by omega) (by omega) (by omega)), e3, setReg_reg, if_pos rfl]
  have hsg4 : s4.reg P.sg = σv := by rw [hF4.param (by omega) hl2 hS4 pS]
  set Sb : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  have hSb : ∀ k ∈ Sb, k < 16 := by decide
  have hctx0 : P.Ctx C s4 := IPA.ctx_of hC hc (hF4.fr (by omega) hl2 hS4)
  have hI : ∀ {t : St NR}, IPF E P.lv Sb s4 t →
      P.Ctx C t ∧ t.reg (r E (P.lv + 0)) = 0 ∧ t.reg (r E (P.lv + 1)) = 1 ∧
      t.reg (r E (P.lv + 13)) = negv σv ∧ t.reg P.sg = σv := by
    intro t hF
    refine ⟨IPA.ctx_of hC hctx0 (hF.fr (by omega) hl2 hSb), ?_, ?_, ?_, ?_⟩
    · rw [hF.get hl2 hSb 0 (by decide) (by omega), h04]
    · rw [hF.get hl2 hSb 1 (by decide) (by omega), h14]
    · rw [hF.get hl2 hSb 13 (by decide) (by omega), h13]
    · rw [hF.param (by omega) hl2 hSb pS, hsg4]
  have hmono : ∀ {S : List ℕ} {t t' : St NR}, IPF E P.lv Sb s4 t → IPF E P.lv S t t' →
      (∀ k ∈ S, k ∈ Sb) → IPF E P.lv Sb s4 t' := fun h1 h2 hS =>
    (h1.trans h2).mono (fun k hk => by
      rcases List.mem_append.mp hk with hk | hk
      · exact hk
      · exact hS k hk)
  have n0 : ∀ k ∈ [9, 10, 12], r E (P.lv + 0) ≠ r E (P.lv + k) := by
    intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    exact P.ne (by omega) (by omega) (by omega)
  have n1 : ∀ k ∈ [9, 10, 12], r E (P.lv + 1) ≠ r E (P.lv + k) := by
    intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    exact P.ne (by omega) (by omega) (by omega)
  obtain ⟨c4, z4, o4, n4, g4⟩ := hI (IPF.refl P.lv Sb s4)
  refine Terminates.seq' (inj_spec P hB4 c4 z4 o4 (r E (P.lv + 0)) (P.ncl (by omega)) n0)
    (fun t1 ht1 => ?_) le_rfl
  obtain ⟨hBt1, hFt1⟩ := ht1
  rw [z4, sgn_cast_zero] at hBt1
  have hG1 := hmono (IPF.refl P.lv Sb s4) hFt1 (by decide)
  obtain ⟨c1, z1, o1, n1', g1⟩ := hI hG1
  refine Terminates.seq' (fwd_spec P hC hAd hdom hpriv hBt1 c1 z1 o1) (fun t2 ht2 => ?_) le_rfl
  obtain ⟨hBt2, hFt2⟩ := ht2
  have hG2 := hmono hG1 hFt2 (by decide)
  obtain ⟨c2, z2, o2, n2, g2⟩ := hI hG2
  refine Terminates.seq' (read_spec P hBt2 c2 z2 o2 P.sg (r E (P.lv + 13)) (P.pncl40 pS)
      (P.ncl40 (by omega)) (P.pne pS (by omega)) (P.ne (by omega) (by omega) (by omega))
      (by rw [n2, g2, sgn_negv]; push_cast; ring)) (fun t3 ht3 => ?_) le_rfl
  obtain ⟨hBt3, hFt3⟩ := ht3
  rw [g2] at hBt3
  have hG3 := hmono hG2 hFt3 (by decide)
  obtain ⟨c3, z3, o3, n3, g3⟩ := hI hG3
  refine Terminates.seq' (bwd_spec P hC hAd hdom hpriv hBt3 c3 z3 o3) (fun t4 ht4 => ?_) le_rfl
  obtain ⟨hBt4, hFt4⟩ := ht4
  rw [phase _ _ _ P.hZo] at hBt4
  have hG4 := hmono hG3 hFt4 (by decide)
  obtain ⟨c4', z4', o4', n4', g4'⟩ := hI hG4
  refine Terminates.seq' (inj_spec P hBt4 c4' z4' o4' (r E (P.lv + 1)) (P.ncl (by omega)) n1)
    (fun t5 ht5 => ?_) le_rfl
  obtain ⟨hBt5, hFt5⟩ := ht5
  have hne : P.fZ ≠ fu P.bU P.N P.L 0 := (fu_ne_out P le_rfl P.hN P.hZo).symm
  rw [o4', sgn_cast_one, inj_update _ _ _ _ hne, inj_inj] at hBt5
  have hg1Z : inj P.bU P.N P.L g 1 P.fZ = g P.fZ := by
    unfold inj; rw [Function.update_of_ne hne]
  rw [hg1Z] at hBt5
  have hG5 := hmono hG4 hFt5 (by decide)
  obtain ⟨c5, z5, o5, n5, g5⟩ := hI hG5
  refine Terminates.seq' (fwd_spec P hC hAd hdom hpriv hBt5 c5 z5 o5) (fun t6 ht6 => ?_) le_rfl
  obtain ⟨hBt6, hFt6⟩ := ht6
  have hG6 := hmono hG5 hFt6 (by decide)
  obtain ⟨c6, z6, o6, n6, g6⟩ := hI hG6
  refine Terminates.seq' (read_spec P hBt6 c6 z6 o6 (r E (P.lv + 13)) P.sg
      (P.ncl40 (by omega)) (P.pncl40 pS) (P.ne (by omega) (by omega) (by omega)) (P.pne pS (by omega))
      (by rw [n6, g6, sgn_negv]; push_cast; ring)) (fun t7 ht7 => ?_) le_rfl
  obtain ⟨hBt7, hFt7⟩ := ht7
  rw [n6] at hBt7
  have hG7 := hmono hG6 hFt7 (by decide)
  obtain ⟨c7, z7, o7, n7, g7⟩ := hI hG7
  refine (bwd_spec P hC hAd hdom hpriv hBt7 c7 z7 o7).mono ?_ le_rfl
  rintro t8 ⟨hBt8, hFt8⟩
  rw [phase _ _ _ P.hZo, sgn_negv] at hBt8
  have hG8 := hmono hG7 hFt8 (by decide)
  refine ⟨?_, (hF4.fr (by omega) hl2 hS4).trans (hG8.fr (by omega) hl2 hSb)⟩
  have tot := ip_total (bU := P.bU) (N := P.N) (L := P.L) (F := F) g P.fZ σ P.hN P.hZo
  simp only at tot
  rw [← tot]
  convert hBt8 using 3
  push_cast; ring
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
variable {E : Env}
def eqIte (x y : Reg) (P Q : Prog NR) : Prog NR := .ite (.lt x y) Q (.ite (.lt y x) Q P)
def xorM (dst a b : Reg) : Prog NR := .ite (.zero a) (.op (.mov dst b)) (negM dst b)
def callP (ent : EntCode) (O : KOps) (tb : ℕ) (KR : Reg) (p q sg X : Reg) (flip : Bool) : Prog NR :=
  Prog.seq (.op (.mov (rg (tb + 40)) p)) (Prog.seq (.op (.mov (rg (tb + 41)) q)) (Prog.seq (ent (rg (tb + 40)) (rg (tb + 41)) (rg (tb + 42)) (rg (tb + 43)) (rg (tb + 44)) (tb + 128)) (Prog.seq (xorM (rg (tb + 45)) sg (rg (tb + 42))) (Prog.seq ((if flip then negM (rg (tb + 46)) (rg (tb + 45)) else .op (.mov (rg (tb + 46)) (rg (tb + 45))))) (O.addVal X (rg (tb + 46)) (rg (tb + 43)) (rg (tb + 44)) KR (tb + 8))))))
theorem ite_spec {c : Cond NR} {P Q : Prog NR} {s : St NR} {F : St NR → Prop} {B B' : ℕ}
    (hT : c.eval E.x s = true → Terminates E.x E.w P s F B)
    (hF : c.eval E.x s = false → Terminates E.x E.w Q s F B) (hB : B + 1 ≤ B') :
    Terminates E.x E.w (.ite c P Q) s F B' :=
  (Terminates.ite hT hF).mono (fun _ h => h) hB
theorem eqIte_spec {x y : Reg} {P Q : Prog NR} {s : St NR} {F : St NR → Prop} {B : ℕ}
    (hT : s.reg x = s.reg y → Terminates E.x E.w P s F B)
    (hF : s.reg x ≠ s.reg y → Terminates E.x E.w Q s F B) :
    Terminates E.x E.w (eqIte x y P Q) s F (B + 2) := by
  refine ite_spec (B := B + 1) (fun h => ?_) (fun h => ?_) le_rfl
  · simp only [Cond.eval, decide_eq_true_eq] at h
    exact (hF (by omega)).mono (fun _ h => h) (by omega)
  · simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at h
    refine ite_spec (B := B) (fun h' => ?_) (fun h' => ?_) le_rfl
    · simp only [Cond.eval, decide_eq_true_eq] at h'
      exact hF (by omega)
    · simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at h'
      exact hT (by omega)
theorem xorM_spec {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} (hB : Base E s g) {dst a b : Reg}
    (hdst : Cl E 128 dst) :
    Terminates E.x E.w (xorM dst a b) s
      (fun s' => Base E s' g ∧ sgn (s'.reg dst) = sgn (s.reg a) * sgn (s.reg b) ∧
        ∀ q, q ≠ dst → s'.reg q = s.reg q) 4 := by
  refine ite_spec (B := 3) (fun h => ?_) (fun h => ?_) le_rfl
  · simp only [Cond.eval, beq_iff_eq] at h
    refine (T_set hB (o := .mov dst b) (q := dst) (v := s.reg b) rfl hdst (hB.2.1 _) ?_).mono
      (fun _ h => h) (by norm_num)
    intro hB'; refine ⟨hB', by simp [h, sgn], fun q hq => by simp [hq]⟩
  · simp only [Cond.eval, beq_eq_false_iff_ne] at h
    refine (negM_spec hB hdst).mono ?_ le_rfl
    rintro s' ⟨hB', hd, hf⟩
    refine ⟨hB', ?_, hf⟩
    rw [hd, sgn_negv]; simp only [sgn, h, if_false]; split_ifs <;> simp
theorem orc_stable : ∀ s₁ s₂ : St NR, E.Pinv s₁ →
    (∀ q, ¬ Scr (E.tb + 128) E.oscr q → s₂.reg q = s₁.reg q) →
    s₂.cat = s₁.cat → s₂.out = s₁.out → E.Pinv s₂ := by
  intro s₁ s₂ hP hr hc ho
  refine E.hstab s₁ s₂ hP (fun q hq => hr q ?_) (by rw [hc]) ho (fun i _ => by rw [hc])
  intro h; apply hq; unfold Scr at *; simp only [engScr]; omega
theorem oCall {ent : EntCode} {d : ℕ} {M : ℕ → ℕ → ℤ} {Bo : ℕ}
    (hent : EntOK E.x E.w ent E.oscr E.Pinv d M Bo) {s : St NR} {g : ℕ → ZMod (2 ^ E.K)}
    (hB : Base E s g) (hi : s.reg (r E 40) < d) (hj : s.reg (r E 41) < d) :
    Terminates E.x E.w (ent (r E 40) (r E 41) (r E 42) (r E 43) (r E 44) (E.tb + 128)) s
      (fun s' => Base E s' g ∧
        entVal (s'.reg (r E 42)) (s'.reg (r E 43)) (s'.reg (r E 44)) =
          M (s.reg (r E 40)) (s.reg (r E 41)) ∧ 2 * s'.reg (r E 43) < 2 ^ E.w ∧ Fr E 45 s s') Bo := by
  have htb := E.htb'
  have hsc : ∀ k, k < 128 → ¬ Scr (E.tb + 128) E.oscr (r E k) := by
    intro k hk h; unfold Scr at h; rw [r_val hk] at h; omega
  have h := hent (r E 40) (r E 41) (r E 42) (r E 43) (r E 44) (E.tb + 128) s
    (by show E.tb + 128 + E.oscr ≤ 512; omega) (by omega) orc_stable
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact hsc _ (by norm_num))
    (by simp [List.nodup_cons, r_inj])
    hB.1 hB.2.1 hB.2.2.1 hi hj
  refine h.mono ?_ le_rfl
  rintro s' ⟨hv, ⟨hfr, hc, ho⟩, hR, hH, hm⟩
  have hFr : Fr E 45 s s' := by
    intro q hq
    apply hfr
    rintro (rfl | rfl | rfl | hs)
    · exact hq (by rw [Cl_r (by norm_num)]; omega)
    · exact hq (by rw [Cl_r (by norm_num)]; omega)
    · exact hq (by rw [Cl_r (by norm_num)]; omega)
    · exact hq (Or.inr (by unfold Scr at hs; exact hs))
  exact ⟨hB.next (by norm_num) (by rw [hc]; exact hB.2.2.2.1) ho hR hH hFr, hv, hm, hFr⟩
def fsg (flip : Bool) : ℤ := if flip then -1 else 1
theorem flipP_spec {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} (hB : Base E s g) (flip : Bool) :
    Terminates E.x E.w
      (if flip then negM (rg (E.tb + 46)) (rg (E.tb + 45)) else .op (.mov (rg (E.tb + 46)) (rg (E.tb + 45)))) s
      (fun s' => Base E s' g ∧ sgn (s'.reg (r E 46)) = fsg flip * sgn (s.reg (r E 45)) ∧
        ∀ q, q ≠ r E 46 → s'.reg q = s.reg q) 3 := by
  have cl : Cl E 128 (r E 46) := by rw [Cl_r (by norm_num)]; omega
  cases flip
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine (T_set hB (o := .mov (r E 46) (r E 45)) (q := r E 46) (v := s.reg (r E 45)) rfl cl
      (hB.2.1 _) ?_).mono (fun _ h => h) (by norm_num)
    intro hB'; refine ⟨hB', by simp [fsg], fun q hq => by simp [hq]⟩
  · simp only [↓reduceIte]
    refine (negM_spec hB (dst := r E 46) (a := r E 45) cl).mono ?_ le_rfl
    rintro s' ⟨hB', hd, hf⟩
    exact ⟨hB', by rw [hd, sgn_negv]; simp [fsg], hf⟩
theorem callP_spec {ent : EntCode} {d : ℕ} {M : ℕ → ℕ → ℤ} {Bo : ℕ}
    (hent : EntOK E.x E.w ent E.oscr E.Pinv d M Bo) {s : St NR} {g : ℕ → ZMod (2 ^ E.K)}
    (hB : Base E s g) {p q sg X : Reg} (hregs : ∀ q' ∈ [p, q, sg, X], ¬ Cl E 56 q') (flip : Bool)
    (hp : s.reg p < d) (hq : s.reg q < d) {fX : ℕ} (hfX : fX < E.nf)
    (hX : s.reg X = E.eb + fX * E.K) :
    Terminates E.x E.w (callP ent E.O E.tb E.KR p q sg X flip) s
      (fun s' => Base E s' (Function.update g fX (g fX + ((sgn (s.reg sg) : ℤ) : ZMod (2 ^ E.K)) *
          ((fsg flip * M (s.reg p) (s.reg q) : ℤ) : ZMod (2 ^ E.K)))) ∧ Fr E 56 s s')
      (Bo + Ku E + 10) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hregs
  obtain ⟨np, nq, ns, nX⟩ := hregs
  have hne : ∀ {q' : Reg} {k : ℕ}, ¬ Cl E 56 q' → 8 ≤ k → k < 56 → q' ≠ r E k := by
    intro q' k h h1 h2 e; subst e; exact h (by rw [Cl_r (by omega)]; omega)
  have cl : ∀ {k : ℕ}, 8 ≤ k → k < 128 → Cl E 128 (r E k) := by
    intro k h1 h2; rw [Cl_r (by omega)]; omega
  have fr56 : ∀ {k : ℕ}, 8 ≤ k → k < 56 → Cl E 56 (r E k) := by
    intro k h1 h2; rw [Cl_r (by omega)]; omega
  unfold callP
  simp only [← r_def]
  refine Terminates.mono ?_ (fun _ h => h) (show 1 + (1 + (Bo + (4 + (3 + Ku E)))) ≤ Bo + Ku E + 10 by omega)
  refine Terminates.seq' (T_set' hB (.mov (r E 40) p) rfl (cl (by norm_num) (by norm_num))
    (hB.2.1 _)) (fun s1 hs1 => ?_) le_rfl
  obtain ⟨e1, hB1⟩ := hs1
  refine Terminates.seq' (T_set' hB1 (.mov (r E 41) q) rfl (cl (by norm_num) (by norm_num))
    (hB1.2.1 _)) (fun s2 hs2 => ?_) le_rfl
  obtain ⟨e2, hB2⟩ := hs2
  have nq40 := hne nq (k := 40) (by norm_num) (by norm_num)
  have h40 : s2.reg (r E 40) = s.reg p := by
    rw [e2, e1]; simp [setReg_reg, r_inj]
  have h41 : s2.reg (r E 41) = s.reg q := by
    rw [e2, e1]; simp [setReg_reg, nq40]
  have F2 : Fr E 56 s s2 := by
    rw [e2, e1]; exact (Fr.setReg (fr56 (by norm_num) (by norm_num)) _).trans
      (Fr.setReg (fr56 (by norm_num) (by norm_num)) _)
  refine Terminates.seq' (oCall hent hB2 (by rw [h40]; exact hp) (by rw [h41]; exact hq))
    (fun s3 hs3 => ?_) le_rfl
  obtain ⟨hB3, hv3, hm3, hf3⟩ := hs3
  rw [h40, h41] at hv3
  have F3 : Fr E 56 s s3 := F2.trans (hf3.mono (by norm_num))
  refine Terminates.seq' (xorM_spec hB3 (dst := r E 45) (a := sg) (b := r E 42)
    (cl (by norm_num) (by norm_num))) (fun s4 hs4 => ?_) le_rfl
  obtain ⟨hB4, hx4, hf4⟩ := hs4
  rw [F3 _ ns] at hx4
  have F4 : Fr E 56 s s4 := F3.trans (fun q' hq' => hf4 q' (fun e => hq' (by rw [e]; exact fr56 (by norm_num) (by norm_num))))
  refine Terminates.seq' (flipP_spec hB4 flip) (fun s5 hs5 => ?_) le_rfl
  obtain ⟨hB5, hx5, hf5⟩ := hs5
  have F5 : Fr E 56 s s5 := F4.trans (fun q' hq' => hf5 q' (fun e => hq' (by rw [e]; exact fr56 (by norm_num) (by norm_num))))
  have g43 : s5.reg (r E 43) = s3.reg (r E 43) := by
    rw [hf5 _ (by rw [Ne, r_inj (by norm_num) (by norm_num)]; omega),
      hf4 _ (by rw [Ne, r_inj (by norm_num) (by norm_num)]; omega)]
  have g44 : s5.reg (r E 44) = s3.reg (r E 44) := by
    rw [hf5 _ (by rw [Ne, r_inj (by norm_num) (by norm_num)]; omega),
      hf4 _ (by rw [Ne, r_inj (by norm_num) (by norm_num)]; omega)]
  have hX5 : s5.reg X = E.eb + fX * E.K := by rw [F5 _ nX, hX]
  have hk := kAdd hB5 X (r E 46) (r E 43) (r E 44)
    (by
      intro q' hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl
      · exact fun h => nX (Cl_mono (by norm_num) h)
      all_goals (rw [Cl_r (by norm_num)]; omega))
    hfX hX5 (by rw [g43]; exact hm3)
  refine hk.mono ?_ (by omega)
  rintro s6 ⟨hB6, hf6⟩
  refine ⟨?_, F5.trans (hf6.mono (by norm_num))⟩
  convert hB6 using 3
  rw [g43, g44, hx5]
  unfold entVal at hv3
  rw [← hv3]
  rw [show sgn (s4.reg (r E 45)) = sgn (s.reg sg) * sgn (s3.reg (r E 42)) from hx4]
  push_cast; ring
def oadP (ent : EntCode) (O : KOps) (tb : ℕ) (KR : Reg) (jR eR : Reg) : Adder :=
  fun mR aR bR sR XR =>
    .ite (.zero mR)
      (.ite (.zero aR) (.ite (.lt jR bR) (callP ent O tb KR jR bR sR XR true) .skip) .skip)
      (eqIte mR eR
        (.ite (.zero bR) (.ite (.lt jR aR) (callP ent O tb KR aR jR sR XR false) .skip) .skip)
        (.ite (.lt jR aR) (.ite (.lt jR bR) (callP ent O tb KR aR bR sR XR false) .skip) .skip))
theorem oad_ok {ent : EntCode} {d : ℕ} {M : ℕ → ℕ → ℤ} {Bo : ℕ}
    (hent : EntOK E.x E.w ent E.oscr E.Pinv d M Bo) {jR eR : Reg} (hjR : ¬ Cl E 56 jR)
    (heR : ¬ Cl E 56 eR) (j e : ℕ) (he : 1 ≤ e) :
    AdderOK E (fun s => s.reg jR = j ∧ s.reg eR = e) 56 (oadP ent E.O E.tb E.KR jR eR)
      (fun m a b => ((innerF M j (e - 1) m a b : ℤ) : ZMod (2 ^ E.K)))
      (fun _ a b => a < d ∧ b < d) (fun _ => False) (Bo + Ku E + 20) := by
  intro mR aR bR sR XR s g fX hregs hB hC hdom hfX _ hX
  obtain ⟨hj, hee⟩ := hC
  obtain ⟨ha, hb⟩ := hdom
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hregs
  obtain ⟨nm, na, nb, ns, nX⟩ := hregs
  set iv := innerF M j (e - 1) (s.reg mR) (s.reg aR) (s.reg bR) with hiv
  have hcall : ∀ (p q : Reg) (flip : Bool), ¬ Cl E 56 p → ¬ Cl E 56 q → s.reg p < d → s.reg q < d →
      iv = fsg flip * M (s.reg p) (s.reg q) →
      Terminates E.x E.w (callP ent E.O E.tb E.KR p q sR XR flip) s
        (fun s' => Base E s' (Function.update g fX (g fX + ((sgn (s.reg sR) : ℤ) : ZMod (2 ^ E.K)) *
          ((iv : ℤ) : ZMod (2 ^ E.K)))) ∧ Fr E 56 s s') (Bo + Ku E + 10) := by
    intro p q flip np nq hp hq hv
    rw [hv]
    exact callP_spec hent hB (by simp [np, nq, ns, nX]) flip hp hq hfX hX
  have hskip : ∀ B, iv = 0 → Terminates E.x E.w (.skip : Prog NR) s
        (fun s' => Base E s' (Function.update g fX (g fX + ((sgn (s.reg sR) : ℤ) : ZMod (2 ^ E.K)) *
          ((iv : ℤ) : ZMod (2 ^ E.K)))) ∧ Fr E 56 s s') B := by
    intro B hv
    refine Terminates.skip ⟨?_, Fr.refl _ _⟩
    rw [hv]; simpa using hB
  have he1 : e - 1 + 1 = e := Nat.sub_add_cancel he
  have he0 : e ≠ 0 := by omega
  show Terminates _ _ (.ite _ _ _) _ _ _
  refine ite_spec (B := Bo + Ku E + 19) (fun h0 => ?_) (fun h0 => ?_) (by omega)
  · simp only [Cond.eval, beq_iff_eq] at h0
    refine ite_spec (B := Bo + Ku E + 18) (fun h1 => ?_) (fun h1 => hskip _ ?_) (by omega)
    · simp only [Cond.eval, beq_iff_eq] at h1
      refine ite_spec (B := Bo + Ku E + 17) (fun h2 => ?_) (fun h2 => hskip _ ?_) (by omega)
      · simp only [Cond.eval, decide_eq_true_eq] at h2
        refine (hcall jR bR true hjR nb (by omega) hb ?_).mono (fun _ h => h) (by omega)
        simp [hiv, innerF, bvec, h0, h1, hj, fsg]; rw [hj] at h2; simp [h2]
      · simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at h2
        simp [hiv, innerF, bvec, h0, h1]; intro h; omega
    · simp only [Cond.eval, beq_eq_false_iff_ne] at h1
      simp [hiv, innerF, h0, h1]
  · simp only [Cond.eval, beq_eq_false_iff_ne] at h0
    refine (eqIte_spec (B := Bo + Ku E + 17) (fun h1 => ?_) (fun h1 => ?_)).mono (fun _ h => h) (by omega)
    · rw [hee] at h1
      refine ite_spec (B := Bo + Ku E + 16) (fun h2 => ?_) (fun h2 => hskip _ ?_) (by omega)
      · simp only [Cond.eval, beq_iff_eq] at h2
        refine ite_spec (B := Bo + Ku E + 15) (fun h3 => ?_) (fun h3 => hskip _ ?_) (by omega)
        · simp only [Cond.eval, decide_eq_true_eq] at h3
          rw [hj] at h3
          refine (hcall aR jR false na hjR ha (by omega) ?_).mono (fun _ h => h) (by omega)
          simp [hiv, innerF, cvec, h0, h1, h2, he1, he0, hj, h3, fsg]
        · simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at h3
          rw [hj] at h3
          simp [hiv, innerF, cvec, h0, h1, h2, he1, he0]; omega
      · simp only [Cond.eval, beq_eq_false_iff_ne] at h2
        simp [hiv, innerF, h0, h1, h2, he1, he0]
    · rw [hee] at h1
      refine ite_spec (B := Bo + Ku E + 16) (fun h2 => ?_) (fun h2 => hskip _ ?_) (by omega)
      · simp only [Cond.eval, decide_eq_true_eq] at h2
        rw [hj] at h2
        refine ite_spec (B := Bo + Ku E + 15) (fun h3 => ?_) (fun h3 => hskip _ ?_) (by omega)
        · simp only [Cond.eval, decide_eq_true_eq] at h3
          rw [hj] at h3
          refine (hcall aR bR false na nb ha hb ?_).mono (fun _ h => h) (by omega)
          have : s.reg mR ≠ e - 1 + 1 := by rw [he1]; exact h1
          simp [hiv, innerF, Dm, h0, this, h2, h3, fsg]
        · simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at h3
          rw [hj] at h3
          have : s.reg mR ≠ e - 1 + 1 := by rw [he1]; exact h1
          simp [hiv, innerF, Dm, h0, this]; intro _ h; omega
      · simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at h2
        rw [hj] at h2
        have : s.reg mR ≠ e - 1 + 1 := by rw [he1]; exact h1
        simp [hiv, innerF, Dm, h0, this]; intro h; omega
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
variable {E : Env}
structure TC (E : Env) where
  d : ℕ
  k : ℕ
  fEi : ℕ
  dR : Reg
  kR : Reg
  dp1R : Reg
  oneR : Reg
  zeroR : Reg
  uBiR : Reg
  EiR : Reg
  hregs : ∀ q ∈ [dR, kR, dp1R, oneR, zeroR, uBiR, EiR], ¬ Cl E 104 q
  hfit : fEi + 1 + (d + 1) * d ≤ E.nf
def TC.C (T : TC E) (s : St NR) : Prop :=
  s.reg T.dR = T.d ∧ s.reg T.kR = T.k ∧ s.reg T.dp1R = T.d + 1 ∧ s.reg T.oneR = 1 ∧
    s.reg T.zeroR = 0 ∧ s.reg T.uBiR = E.eb + (T.fEi + 1) * E.K ∧ s.reg T.EiR = E.eb + T.fEi * E.K
theorem TC.C_pres (T : TC E) {hi : ℕ} (hhi : hi ≤ 104) {s s' : St NR} (h : T.C s) (hf : Fr E hi s s') :
    T.C s' := by
  have hr := T.hregs
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hr
  have f : ∀ q, ¬ Cl E 104 q → s'.reg q = s.reg q := fun q hq => hf q (fun hc => hq (Cl_mono hhi hc))
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h
  exact ⟨by rw [f _ n1, c1], by rw [f _ n2, c2], by rw [f _ n3, c3], by rw [f _ n4, c4],
    by rw [f _ n5, c5], by rw [f _ n6, c6], by rw [f _ n7, c7]⟩
theorem cIP_mono {A N L L' : ℕ} (h : L ≤ L') : cIP E A N L ≤ cIP E A N L' := by
  have : cFwd E A N L ≤ cFwd E A N L' := by unfold cFwd; gcongr
  unfold cIP; omega
section Progs
variable (ent : EntCode) (O : KOps) (tb : ℕ) (KR dR kR dp1R oneR zeroR uBiR EiR : Reg)
def tailP (sR XR : Reg) : Prog NR :=
  .ite (.zero (rg (tb + 72))) (O.addVal XR sR oneR zeroR KR (tb + 8))
    (eqIte (rg (tb + 72)) oneR (callP ent O tb KR (rg (tb + 74)) (rg (tb + 74)) sR XR true)
      (Prog.seq (.op (.mov (rg (tb + 73)) (rg (tb + 72)))) (Prog.seq (.op (.dec (rg (tb + 73)))) (ipP O tb KR (oadP ent O tb KR (rg (tb + 74)) (rg (tb + 73))) 56 dR (rg (tb + 72)) uBiR EiR XR sR))))
def tadP : Adder := fun mR aR bR sR XR =>
  .ite (.zero mR)
    (.ite (.zero aR) (eqIte bR kR (O.addVal XR sR oneR zeroR KR (tb + 8)) .skip) .skip)
    (eqIte mR dp1R
      (.ite (.zero aR) (.ite (.zero bR) (O.addVal XR sR oneR zeroR KR (tb + 8)) .skip) .skip)
      (.ite (.lt aR bR) .skip
        (Prog.seq (.op (.mov (rg (tb + 72)) aR)) (Prog.seq (.op (.sub (rg (tb + 72)) bR)) (Prog.seq (.op (.mov (rg (tb + 74)) mR)) (Prog.seq (.op (.dec (rg (tb + 74)))) (tailP ent O tb KR dR oneR zeroR uBiR EiR sR XR)))))))
end Progs
def innerIPA (T : TC E) (l fX : ℕ) (XR sR : Reg) (hl2 : 2 ≤ l) (hld : l ≤ T.d) (hfX : fX < T.fEi)
    (hXR : ¬ Cl E 72 XR) (hsR : ¬ Cl E 72 sR) : IPA E where
  lv := 56
  NRg := T.dR
  LRg := r E 72
  uB := T.uBiR
  EA := T.EiR
  ZA := XR
  sg := sR
  N := T.d
  L := l
  bU := T.fEi + 1
  fE := T.fEi
  fZ := fX
  hlv1 := by norm_num
  hlv2 := by norm_num
  hregs := by
    have hr := T.hregs
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr ⊢
    obtain ⟨n1, -, -, -, -, n6, n7⟩ := hr
    refine ⟨fun h => n1 (Cl_mono (by norm_num) h), by rw [Cl_r (by norm_num)]; omega,
      fun h => n6 (Cl_mono (by norm_num) h), fun h => n7 (Cl_mono (by norm_num) h), hXR, hsR⟩
  hN := by omega
  hblk := by
    have := T.hfit
    have : (l + 1) * T.d ≤ (T.d + 1) * T.d := Nat.mul_le_mul_right _ (by omega)
    omega
  hfE := by have := T.hfit; omega
  hfZ := by have := T.hfit; omega
  hEo := Or.inl (by omega)
  hZo := Or.inl (by omega)
  hEZ := by omega
theorem cast_e0 : (fun a => ((e0 a : ℤ) : ZMod (2 ^ E.K))) = e0 := by
  funext a; unfold e0; split_ifs <;> simp
def cIn (E : Env) (Bo : ℕ) : ℕ := Bo + Ku E + 20
def cTail (E : Env) (Bo d : ℕ) : ℕ := cIP E (cIn E Bo) d d + Bo + Ku E + 20
theorem add1_spec {T : TC E} {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} (hB : Base E s g) (hC : T.C s)
    {sR XR : Reg} (hsR : ¬ Cl E 40 sR) (hXR : ¬ Cl E 40 XR) {fX : ℕ} (hfX : fX < E.nf)
    (hX : s.reg XR = E.eb + fX * E.K) :
    Terminates E.x E.w (E.O.addVal XR sR T.oneR T.zeroR E.KR (E.tb + 8)) s
      (fun s' => Base E s' (Function.update g fX (g fX + ((sgn (s.reg sR) : ℤ) : ZMod (2 ^ E.K)) *
        ((1 : ℤ) : ZMod (2 ^ E.K)))) ∧ Fr E 40 s s') (Ku E) := by
  have hr := T.hregs
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
  obtain ⟨-, -, -, n4, n5, -, -⟩ := hr
  have h16 := two_pow_w (E := E)
  refine (kAdd hB XR sR T.oneR T.zeroR ?_ hfX hX (by rw [hC.2.2.2.1]; omega)).mono ?_ le_rfl
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hXR
    · exact hsR
    · exact fun h => n4 (Cl_mono (by norm_num) h)
    · exact fun h => n5 (Cl_mono (by norm_num) h)
  · rintro s' ⟨hB', hf⟩
    refine ⟨?_, hf⟩
    rw [hC.2.2.2.1, hC.2.2.2.2.1] at hB'
    simpa using hB'
theorem tail_spec {ent : EntCode} {M : ℕ → ℕ → ℤ} {Bo : ℕ} (T : TC E)
    (hent : EntOK E.x E.w ent E.oscr E.Pinv T.d M Bo) {s : St NR} {g : ℕ → ZMod (2 ^ E.K)}
    (hB : Base E s g) (hC : T.C s) {sR XR : Reg} (hsR : ¬ Cl E 88 sR) (hXR : ¬ Cl E 88 XR)
    {fX : ℕ} (hfX : fX < T.fEi) (hX : s.reg XR = E.eb + fX * E.K) {l j : ℕ}
    (hl : s.reg (r E 72) = l) (hj : s.reg (r E 74) = j) (hld : l ≤ T.d) (hjd : j < T.d) :
    Terminates E.x E.w (tailP ent E.O E.tb E.KR T.dR T.oneR T.zeroR T.uBiR T.EiR sR XR) s
      (fun s' => Base E s' (Function.update g fX (g fX + ((sgn (s.reg sR) : ℤ) : ZMod (2 ^ E.K)) *
        ((tco M T.d j l : ℤ) : ZMod (2 ^ E.K)))) ∧ Fr E 88 s s') (cTail E Bo T.d) := by
  have hfn : fX < E.nf := by have := T.hfit; omega
  have h40 : ∀ {q}, ¬ Cl E 88 q → ¬ Cl E 40 q := fun h hc => h (Cl_mono (by norm_num) hc)
  have h56 : ∀ {q}, ¬ Cl E 88 q → ¬ Cl E 56 q := fun h hc => h (Cl_mono (by norm_num) hc)
  have h72 : ∀ {q}, ¬ Cl E 88 q → ¬ Cl E 72 q := fun h hc => h (Cl_mono (by norm_num) hc)
  have n74 : ¬ Cl E 56 (r E 74) := by rw [Cl_r (by norm_num)]; omega
  have hr := T.hregs
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr
  obtain ⟨-, -, -, n4, -, -, -⟩ := hr
  unfold tailP
  simp only [← r_def]
  refine ite_spec (B := cTail E Bo T.d - 1) (fun h0 => ?_) (fun h0 => ?_) (by unfold cTail; omega)
  · simp only [Cond.eval, beq_iff_eq] at h0
    rw [hl] at h0; subst h0
    refine (add1_spec hB hC (h40 hsR) (h40 hXR) hfn hX).mono ?_ (by unfold cTail; omega)
    rintro s' ⟨hB', hf⟩
    exact ⟨by simpa [tco] using hB', hf.mono (by norm_num)⟩
  · simp only [Cond.eval, beq_eq_false_iff_ne] at h0
    rw [hl] at h0
    refine (eqIte_spec (B := cTail E Bo T.d - 3) (fun h1 => ?_) (fun h1 => ?_)).mono (fun _ h => h)
      (by unfold cTail; omega)
    · rw [hl, hC.2.2.2.1] at h1; subst h1
      refine (callP_spec hent hB (by simp [n74, h56 hsR, h56 hXR]) true (by rw [hj]; exact hjd)
        (by rw [hj]; exact hjd) hfn hX).mono ?_ (by unfold cTail; omega)
      rintro s' ⟨hB', hf⟩
      refine ⟨?_, hf.mono (by norm_num)⟩
      rw [hj] at hB'
      simpa [tco, fsg] using hB'
    · rw [hl, hC.2.2.2.1] at h1
      have hl2 : 2 ≤ l := by omega
      have cl73 : Cl E 128 (r E 73) := by rw [Cl_r (by norm_num)]; omega
      refine Terminates.seq' (T_set' hB (.mov (r E 73) (r E 72)) rfl cl73 (hB.2.1 _))
        (fun s1 hs1 => ?_) (show 1 + (cTail E Bo T.d - 4) ≤ cTail E Bo T.d - 3 by unfold cTail; omega)
      obtain ⟨rfl, hB1⟩ := hs1
      refine Terminates.seq' (T_set' hB1 (.dec (r E 73)) rfl cl73
        (lt_of_le_of_lt (Nat.sub_le _ _) (hB1.2.1 _))) (fun s2 hs2 => ?_)
        (show 1 + cIP E (cIn E Bo) T.d l ≤ cTail E Bo T.d - 4 by
          have := cIP_mono (E := E) (A := cIn E Bo) (N := T.d) hld; unfold cTail; omega)
      obtain ⟨rfl, hB2⟩ := hs2
      have F2 : Fr E 88 s (CatalyticMatching.Impl.setReg (CatalyticMatching.Impl.setReg s (r E 73)
          (s.reg (r E 72))) (r E 73) ((CatalyticMatching.Impl.setReg s (r E 73) (s.reg (r E 72))).reg
            (r E 73) - 1)) := by
        have c : Cl E 88 (r E 73) := by rw [Cl_r (by norm_num)]; omega
        exact (Fr.setReg c _).trans (Fr.setReg c _)
      set s2 := CatalyticMatching.Impl.setReg (CatalyticMatching.Impl.setReg s (r E 73)
          (s.reg (r E 72))) (r E 73) ((CatalyticMatching.Impl.setReg s (r E 73) (s.reg (r E 72))).reg
            (r E 73) - 1) with hs2
      have v73 : s2.reg (r E 73) = l - 1 := by rw [hs2]; simp [hl]
      have v72 : s2.reg (r E 72) = l := by rw [hs2]; simp [hl]
      have v74 : s2.reg (r E 74) = j := by rw [hs2]; simp [hj]
      have hC2 : T.C s2 := T.C_pres (by norm_num) hC F2
      have hsR2 : s2.reg sR = s.reg sR := F2 _ hsR
      have hX2 : s2.reg XR = E.eb + fX * E.K := by rw [F2 _ hXR, hX]
      let P := innerIPA T l fX XR sR hl2 hld hfX (h72 hXR) (h72 hsR)
      have hAd := oad_ok hent (jR := r E 74) (eR := r E 73) n74
        (by rw [Cl_r (by norm_num)]; omega) j (l - 1) (by omega)
      have hip := ip_spec P (C := fun s => s.reg (r E 74) = j ∧ s.reg (r E 73) = l - 1)
        (by
          rintro u u' ⟨hu1, hu2⟩ hf
          refine ⟨by rw [hf _ (by rw [Cl_r (by norm_num)]; show ¬ (8 ≤ 74 ∧ 74 < 56 + 16); omega), hu1],
            by rw [hf _ (by rw [Cl_r (by norm_num)]; show ¬ (8 ≤ 73 ∧ 73 < 56 + 16); omega), hu2]⟩)
        hAd (by intro m a b _ ha hb; exact ⟨ha, hb⟩) (by simp) hB2
        ⟨hC2.1, v72, hC2.2.2.2.2.2.1, hC2.2.2.2.2.2.2, hX2, v74, v73⟩
      refine hip.mono ?_ le_rfl
      rintro s' ⟨hB', hf⟩
      refine ⟨?_, F2.trans (hf.mono (show 56 + 16 ≤ 88 by norm_num))⟩
      have key : iprod (fun m a b => ((innerF M j (l - 1 - 1) m a b : ℤ) : ZMod (2 ^ E.K))) T.d e0 0 l 0 =
          ((tco M T.d j l : ℤ) : ZMod (2 ^ E.K)) := by
        have h0' : l ≠ 0 := by omega
        have h1' : l ≠ 1 := by omega
        rw [show l - 1 - 1 = l - 2 by omega]
        simp only [tco, h0', h1', if_false]
        rw [← cast_e0]
        exact (iprod_map (Int.castRingHom (ZMod (2 ^ E.K))) _ _ _ 0 l 0).symm
      have e1 : P.fZ = fX := rfl
      have e2 : P.sg = sR := rfl
      have e3 : P.N = T.d := rfl
      have e4 : P.L = l := rfl
      rw [e1, e2, e3, e4, hsR2, key] at hB'
      exact hB'
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
variable {E : Env}
theorem tad_ok {ent : EntCode} {M : ℕ → ℕ → ℤ} {Bo : ℕ} (T : TC E)
    (hent : EntOK E.x E.w ent E.oscr E.Pinv T.d M Bo) :
    AdderOK E T.C 88 (tadP ent E.O E.tb E.KR T.dR T.kR T.dp1R T.oneR T.zeroR T.uBiR T.EiR)
      (fun m a b => ((outerF M T.d T.k m a b : ℤ) : ZMod (2 ^ E.K)))
      (fun m a b => m < T.d + 2 ∧ a < T.d + 1 ∧ b < T.d + 1) (fun f => T.fEi ≤ f)
      (cTail E Bo T.d + 10) := by
  intro mR aR bR sR XR s g fX hregs hB hC hdom hfX hpriv hX
  obtain ⟨hm, ha, hb⟩ := hdom
  have hfE : fX < T.fEi := by simp only [not_le] at hpriv; exact hpriv
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hregs
  obtain ⟨nm, na, nb, ns, nX⟩ := hregs
  have h40 : ∀ {q}, ¬ Cl E 88 q → ¬ Cl E 40 q := fun h hc => h (Cl_mono (by norm_num) hc)
  set ov := outerF M T.d T.k (s.reg mR) (s.reg aR) (s.reg bR) with hov
  have hskip : ∀ B, ov = 0 → Terminates E.x E.w (.skip : Prog NR) s
        (fun s' => Base E s' (Function.update g fX (g fX + ((sgn (s.reg sR) : ℤ) : ZMod (2 ^ E.K)) *
          ((ov : ℤ) : ZMod (2 ^ E.K)))) ∧ Fr E 88 s s') B := by
    intro B hv
    refine Terminates.skip ⟨?_, Fr.refl _ _⟩
    rw [hv]; simpa using hB
  have hadd : ∀ B, Ku E ≤ B → ov = 1 → Terminates E.x E.w
        (E.O.addVal XR sR T.oneR T.zeroR E.KR (E.tb + 8)) s
        (fun s' => Base E s' (Function.update g fX (g fX + ((sgn (s.reg sR) : ℤ) : ZMod (2 ^ E.K)) *
          ((ov : ℤ) : ZMod (2 ^ E.K)))) ∧ Fr E 88 s s') B := by
    intro B hBk hv
    refine (add1_spec hB hC (h40 ns) (h40 nX) (by have := T.hfit; omega) hX).mono ?_ hBk
    rintro s' ⟨hB', hf⟩
    rw [hv]; exact ⟨hB', hf.mono (by norm_num)⟩
  have hKu : Ku E ≤ cTail E Bo T.d := by unfold cTail; omega
  show Terminates _ _ (.ite _ _ _) _ _ _
  refine ite_spec (B := cTail E Bo T.d + 9) (fun h0 => ?_) (fun h0 => ?_) le_rfl
  · simp only [Cond.eval, beq_iff_eq] at h0
    refine ite_spec (B := cTail E Bo T.d + 8) (fun h1 => ?_) (fun h1 => hskip _ ?_) le_rfl
    · simp only [Cond.eval, beq_iff_eq] at h1
      refine (eqIte_spec (B := cTail E Bo T.d + 6) (fun h2 => hadd _ (by omega) ?_)
        (fun h2 => hskip _ ?_)).mono (fun _ h => h) le_rfl
      · rw [hC.2.1] at h2; simp [hov, outerF, h0, h1, h2]
      · rw [hC.2.1] at h2; simp [hov, outerF, h0, h1, h2]
    · simp only [Cond.eval, beq_eq_false_iff_ne] at h1
      simp [hov, outerF, h0, h1]
  · simp only [Cond.eval, beq_eq_false_iff_ne] at h0
    refine (eqIte_spec (B := cTail E Bo T.d + 7) (fun h1 => ?_) (fun h1 => ?_)).mono (fun _ h => h)
      le_rfl
    · rw [hC.2.2.1] at h1
      refine ite_spec (B := cTail E Bo T.d + 6) (fun h2 => ?_) (fun h2 => hskip _ ?_) (by omega)
      · simp only [Cond.eval, beq_iff_eq] at h2
        refine ite_spec (B := cTail E Bo T.d + 5) (fun h3 => hadd _ (by omega) ?_)
          (fun h3 => hskip _ ?_) le_rfl
        · simp only [Cond.eval, beq_iff_eq] at h3; simp [hov, outerF, h1, h2, h3]
        · simp only [Cond.eval, beq_eq_false_iff_ne] at h3; simp [hov, outerF, h1, h2, h3]
      · simp only [Cond.eval, beq_eq_false_iff_ne] at h2; simp [hov, outerF, h1, h2]
    · rw [hC.2.2.1] at h1
      refine ite_spec (B := cTail E Bo T.d + 6) (fun h2 => hskip _ ?_) (fun h2 => ?_) (by omega)
      · simp only [Cond.eval, decide_eq_true_eq] at h2
        simp [hov, outerF, h0, h1]; intro h; omega
      · simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at h2
        have c72 : Cl E 128 (r E 72) := by rw [Cl_r (by norm_num)]; omega
        have c74 : Cl E 128 (r E 74) := by rw [Cl_r (by norm_num)]; omega
        have d72 : Cl E 88 (r E 72) := by rw [Cl_r (by norm_num)]; omega
        have d74 : Cl E 88 (r E 74) := by rw [Cl_r (by norm_num)]; omega
        have ne : ∀ {q k}, ¬ Cl E 88 q → Cl E 88 (r E k) → q ≠ r E k :=
          fun h hk e => h (e ▸ hk)
        simp only [← r_def]
        refine Terminates.seq' (T_set' hB (.mov (r E 72) aR) rfl c72 (hB.2.1 _))
          (fun s1 hs1 => ?_) (show 1 + (1 + (1 + (1 + cTail E Bo T.d))) ≤ cTail E Bo T.d + 6 by omega)
        obtain ⟨rfl, hB1⟩ := hs1
        refine Terminates.seq' (T_set' hB1 (.sub (r E 72) bR) rfl c72
          (lt_of_le_of_lt (Nat.sub_le _ _) (hB1.2.1 _))) (fun s2 hs2 => ?_) le_rfl
        obtain ⟨rfl, hB2⟩ := hs2
        refine Terminates.seq' (T_set' hB2 (.mov (r E 74) mR) rfl c74 (hB2.2.1 _))
          (fun s3 hs3 => ?_) le_rfl
        obtain ⟨rfl, hB3⟩ := hs3
        refine Terminates.seq' (T_set' hB3 (.dec (r E 74)) rfl c74
          (lt_of_le_of_lt (Nat.sub_le _ _) (hB3.2.1 _))) (fun s4 hs4 => ?_) le_rfl
        obtain ⟨e4, hB4⟩ := hs4
        have F4 : Fr E 88 s s4 := by
          rw [e4]
          exact (((Fr.setReg d72 _).trans (Fr.setReg d72 _)).trans (Fr.setReg d74 _)).trans
            (Fr.setReg d74 _)
        have r74_72 : r E 74 ≠ r E 72 := by rw [Ne, r_inj (by norm_num) (by norm_num)]; omega
        have v72 : s4.reg (r E 72) = s.reg aR - s.reg bR := by
          rw [e4]; simp [ne na d72, ne nb d72, r74_72.symm, r74_72]
        have v74 : s4.reg (r E 74) = s.reg mR - 1 := by
          rw [e4]; simp [ne nm d72, ne nm d74, r74_72]
        refine (tail_spec T hent hB4 (T.C_pres (by norm_num) hC F4) (sR := sR) (XR := XR) ns nX
          hfE (by rw [F4 _ nX, hX]) v72 v74 (by omega) (by omega)).mono ?_ le_rfl
        rintro s' ⟨hB', hf⟩
        refine ⟨?_, F4.trans hf⟩
        rw [F4 _ ns] at hB'
        have : outerF M T.d T.k (s.reg mR) (s.reg aR) (s.reg bR) =
            tco M T.d (s.reg mR - 1) (s.reg aR - s.reg bR) := by
          simp [outerF, h0, h1, h2]
        rw [this]; exact hB'
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
variable {E : Env}
def nfOf (d : ℕ) : ℕ := 3 + (d + 3) * (d + 1) + (d + 1) * d
def phaseAP (tb : ℕ) (KR ebR dR : Reg) : Prog NR :=
  Prog.seq (.op (.clr (rg (tb + 110)))) (Prog.seq (.op (.inc (rg (tb + 110)))) (Prog.seq (.op (.clr (rg (tb + 111)))) (Prog.seq (.op (.mov (rg (tb + 104)) dR)) (Prog.seq (.op (.inc (rg (tb + 104)))) (Prog.seq (.op (.mov (rg (tb + 105)) (rg (tb + 104)))) (Prog.seq (.op (.inc (rg (tb + 105)))) (Prog.seq (.op (.mov (rg (tb + 113)) (rg (tb + 105)))) (Prog.seq (.op (.inc (rg (tb + 113)))) (Prog.seq (.op (.mov (rg (tb + 114)) (rg (tb + 110)))) (Prog.seq (.op (.inc (rg (tb + 114)))) (Prog.seq (.op (.mov (rg (tb + 107)) ebR)) (Prog.seq (.op (.add (rg (tb + 107)) KR)) (Prog.seq (.op (.mov (rg (tb + 106)) (rg (tb + 107)))) (.op (.add (rg (tb + 106)) KR)))))))))))))))
theorem phaseA {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} (hB : Base E s g) {ebR dR : Reg}
    (hebR : ¬ Cl E 128 ebR) (hdR : ¬ Cl E 128 dR) {d : ℕ} (hd : s.reg dR = d)
    (hd3 : d + 3 < 2 ^ E.w) (heb : s.reg ebR = E.eb) (h2K : E.eb + 2 * E.K < 2 ^ E.w) :
    Terminates E.x E.w (phaseAP E.tb E.KR ebR dR) s
      (fun s' => Base E s' g ∧ Fr E 128 s s' ∧ s'.reg (r E 110) = 1 ∧ s'.reg (r E 111) = 0 ∧
        s'.reg (r E 104) = d + 1 ∧ s'.reg (r E 105) = d + 2 ∧ s'.reg (r E 113) = d + 3 ∧
        s'.reg (r E 114) = 2 ∧ s'.reg (r E 107) = E.eb + E.K ∧
        s'.reg (r E 106) = E.eb + 2 * E.K) 15 := by
  have hK := hB.2.2.2.2.2
  have hKR : ¬ Cl E 128 E.KR := KR_not_Cl le_rfl
  have h16 := two_pow_w (E := E)
  have nK : ∀ k, 8 ≤ k → k < 128 → E.KR ≠ r E k := fun k h1 hk e => hKR (by rw [e, Cl_r hk]; omega)
  have neb : ∀ k, 8 ≤ k → k < 128 → ebR ≠ r E k := fun k h1 hk e => hebR (by rw [e, Cl_r hk]; omega)
  have nd : ∀ k, 8 ≤ k → k < 128 → dR ≠ r E k := fun k h1 hk e => hdR (by rw [e, Cl_r hk]; omega)
  unfold phaseAP
  simp only [← r_def]
  refine Terminates.mono ?_ (fun _ h => h)
    (show 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))))) ≤ 15
      by norm_num)
  (refine Terminates.seq' (T_set' ‹Base E _ _› (.clr (r E 110)) rfl (by rw [Cl_r (by norm_num)]; omega) (by first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _ | exact (‹Base E _ _›).2.1 _)) (fun _ hs => ?_) le_rfl; obtain ⟨he, _⟩ := hs; subst he); (refine Terminates.seq' (T_set' ‹Base E _ _› (.inc (r E 110)) rfl (by rw [Cl_r (by norm_num)]; omega) (by first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _ | exact (‹Base E _ _›).2.1 _)) (fun _ hs => ?_) le_rfl; obtain ⟨he, _⟩ := hs; subst he); (refine Terminates.seq' (T_set' ‹Base E _ _› (.clr (r E 111)) rfl (by rw [Cl_r (by norm_num)]; omega) (by first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _ | exact (‹Base E _ _›).2.1 _)) (fun _ hs => ?_) le_rfl; obtain ⟨he, _⟩ := hs; subst he)
  (refine Terminates.seq' (T_set' ‹Base E _ _› (.mov (r E 104) dR) rfl (by rw [Cl_r (by norm_num)]; omega) (by first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _ | exact (‹Base E _ _›).2.1 _)) (fun _ hs => ?_) le_rfl; obtain ⟨he, _⟩ := hs; subst he); (refine Terminates.seq' (T_set' ‹Base E _ _› (.inc (r E 104)) rfl (by rw [Cl_r (by norm_num)]; omega) (by first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _ | exact (‹Base E _ _›).2.1 _)) (fun _ hs => ?_) le_rfl; obtain ⟨he, _⟩ := hs; subst he)
  (refine Terminates.seq' (T_set' ‹Base E _ _› (.mov (r E 105) (r E 104)) rfl (by rw [Cl_r (by norm_num)]; omega) (by first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _ | exact (‹Base E _ _›).2.1 _)) (fun _ hs => ?_) le_rfl; obtain ⟨he, _⟩ := hs; subst he); (refine Terminates.seq' (T_set' ‹Base E _ _› (.inc (r E 105)) rfl (by rw [Cl_r (by norm_num)]; omega) (by first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _ | exact (‹Base E _ _›).2.1 _)) (fun _ hs => ?_) le_rfl; obtain ⟨he, _⟩ := hs; subst he)
  (refine Terminates.seq' (T_set' ‹Base E _ _› (.mov (r E 113) (r E 105)) rfl (by rw [Cl_r (by norm_num)]; omega) (by first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _ | exact (‹Base E _ _›).2.1 _)) (fun _ hs => ?_) le_rfl; obtain ⟨he, _⟩ := hs; subst he); (refine Terminates.seq' (T_set' ‹Base E _ _› (.inc (r E 113)) rfl (by rw [Cl_r (by norm_num)]; omega) (by first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _ | exact (‹Base E _ _›).2.1 _)) (fun _ hs => ?_) le_rfl; obtain ⟨he, _⟩ := hs; subst he)
  (refine Terminates.seq' (T_set' ‹Base E _ _› (.mov (r E 114) (r E 110)) rfl (by rw [Cl_r (by norm_num)]; omega) (by first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _ | exact (‹Base E _ _›).2.1 _)) (fun _ hs => ?_) le_rfl; obtain ⟨he, _⟩ := hs; subst he); (refine Terminates.seq' (T_set' ‹Base E _ _› (.inc (r E 114)) rfl (by rw [Cl_r (by norm_num)]; omega) (by first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _ | exact (‹Base E _ _›).2.1 _)) (fun _ hs => ?_) le_rfl; obtain ⟨he, _⟩ := hs; subst he)
  (refine Terminates.seq' (T_set' ‹Base E _ _› (.mov (r E 107) ebR) rfl (by rw [Cl_r (by norm_num)]; omega) (by first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _ | exact (‹Base E _ _›).2.1 _)) (fun _ hs => ?_) le_rfl; obtain ⟨he, _⟩ := hs; subst he); (refine Terminates.seq' (T_set' ‹Base E _ _› (.add (r E 107) E.KR) rfl (by rw [Cl_r (by norm_num)]; omega) (by first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _ | exact (‹Base E _ _›).2.1 _)) (fun _ hs => ?_) le_rfl; obtain ⟨he, _⟩ := hs; subst he)
  (refine Terminates.seq' (T_set' ‹Base E _ _› (.mov (r E 106) (r E 107)) rfl (by rw [Cl_r (by norm_num)]; omega) (by first | exact Nat.mod_lt _ (Nat.two_pow_pos _) | exact Nat.two_pow_pos _ | exact (‹Base E _ _›).2.1 _)) (fun _ hs => ?_) le_rfl; obtain ⟨he, _⟩ := hs; subst he)
  refine T_set ‹Base E _ _› (o := .add (r E 106) E.KR) rfl (by rw [Cl_r (by norm_num)]; omega)
    (Nat.mod_lt _ (Nat.two_pow_pos _)) (fun hB' => ?_)
  have m1 : (0 + 1) % 2 ^ E.w = 1 := Nat.mod_eq_of_lt (by omega)
  have m2 : (1 + 1) % 2 ^ E.w = 2 := Nat.mod_eq_of_lt (by omega)
  have m3 : (d + 1) % 2 ^ E.w = d + 1 := Nat.mod_eq_of_lt (by omega)
  have m4 : (d + 1 + 1) % 2 ^ E.w = d + 2 := Nat.mod_eq_of_lt (by omega)
  have m5 : (d + 2 + 1) % 2 ^ E.w = d + 3 := Nat.mod_eq_of_lt (by omega)
  have m6 : (E.eb + E.K) % 2 ^ E.w = E.eb + E.K := Nat.mod_eq_of_lt (by omega)
  have m7 : (E.eb + E.K + E.K) % 2 ^ E.w = E.eb + 2 * E.K := by rw [Nat.mod_eq_of_lt (by omega)]; ring
  refine ⟨hB', ?_, ?_⟩
  · intro q hq
    have : ∀ k, 8 ≤ k → k < 128 → q ≠ r E k := fun k h1 hk e => hq (by rw [e, Cl_r hk]; omega)
    simp [Op.sem, this]
  · simp [Op.sem, nK, neb, nd, hd, heb, hK, m1, m2, m3, m4, m5, m6, m7]
def runP (ent : EntCode) (O : KOps) (tb : ℕ) (KR ebR dR kR sgR : Reg) : Prog NR :=
  Prog.seq (phaseAP tb KR ebR dR) (Prog.seq (idxM (rg (tb + 112)) (rg (tb + 114)) (rg (tb + 113)) (rg (tb + 104)) (rg (tb + 115))) (Prog.seq (addrM KR (rg (tb + 109)) ebR (rg (tb + 112)) (rg (tb + 115))) (Prog.seq (.op (.mov (rg (tb + 108)) (rg (tb + 109)))) (Prog.seq (.op (.add (rg (tb + 108)) KR)) (ipP O tb KR (tadP ent O tb KR dR kR (rg (tb + 104)) (rg (tb + 110)) (rg (tb + 111))
      (rg (tb + 108)) (rg (tb + 109)))
    88 (rg (tb + 104)) (rg (tb + 105)) (rg (tb + 106)) (rg (tb + 107)) ebR sgR)))))
def fEiOf (d : ℕ) : ℕ := 2 + (d + 3) * (d + 1)
def outerIPA (d : ℕ) (ebR sgR : Reg) (hnf : E.nf = nfOf d) (hebR : ¬ Cl E 128 ebR)
    (hsgR : ¬ Cl E 128 sgR) : IPA E where
  lv := 88
  NRg := r E 104
  LRg := r E 105
  uB := r E 106
  EA := r E 107
  ZA := ebR
  sg := sgR
  N := d + 1
  L := d + 2
  bU := 2
  fE := 1
  fZ := 0
  hlv1 := by norm_num
  hlv2 := by norm_num
  hregs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨by rw [Cl_r (by norm_num)]; omega, by rw [Cl_r (by norm_num)]; omega,
      by rw [Cl_r (by norm_num)]; omega, by rw [Cl_r (by norm_num)]; omega,
      fun h => hebR (Cl_mono (by norm_num) h), fun h => hsgR (Cl_mono (by norm_num) h)⟩
  hN := by omega
  hblk := by rw [hnf]; unfold nfOf; ring_nf; omega
  hfE := by rw [hnf]; unfold nfOf; omega
  hfZ := by rw [hnf]; unfold nfOf; omega
  hEo := Or.inl (by omega)
  hZo := Or.inl (by omega)
  hEZ := by omega
def topTC (d k : ℕ) (dR kR : Reg) (hnf : E.nf = nfOf d) (hdR : ¬ Cl E 128 dR)
    (hkR : ¬ Cl E 128 kR) : TC E where
  d := d
  k := k
  fEi := fEiOf d
  dR := dR
  kR := kR
  dp1R := r E 104
  oneR := r E 110
  zeroR := r E 111
  uBiR := r E 108
  EiR := r E 109
  hregs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨fun h => hdR (Cl_mono (by norm_num) h), fun h => hkR (Cl_mono (by norm_num) h),
      by rw [Cl_r (by norm_num)]; omega, by rw [Cl_r (by norm_num)]; omega,
      by rw [Cl_r (by norm_num)]; omega, by rw [Cl_r (by norm_num)]; omega,
      by rw [Cl_r (by norm_num)]; omega⟩
  hfit := by rw [hnf]; unfold nfOf fEiOf; omega
def cRun (E : Env) (Bo d : ℕ) : ℕ :=
  15 + ((3 * (d + 3) + 5) + ((3 * fEiOf d + 5) + (1 + (1 + cIP E (cTail E Bo d + 10) (d + 1) (d + 2)))))
theorem run_spec {ent : EntCode} {M : ℕ → ℕ → ℤ} {Bo d k : ℕ} (hnf : E.nf = nfOf d)
    (hent : EntOK E.x E.w ent E.oscr E.Pinv d M Bo) {s : St NR} {g : ℕ → ZMod (2 ^ E.K)}
    (hB : Base E s g) {ebR dR kR sgR : Reg} (hebR : ¬ Cl E 128 ebR) (hdR : ¬ Cl E 128 dR)
    (hkR : ¬ Cl E 128 kR) (hsgR : ¬ Cl E 128 sgR) (hd : s.reg dR = d) (hk : s.reg kR = k)
    (hkd : k ≤ d) (heb : s.reg ebR = E.eb) (hd3 : d + 3 < 2 ^ E.w) :
    Terminates E.x E.w (runP ent E.O E.tb E.KR ebR dR kR sgR) s
      (fun s' => Base E s' (Function.update g 0 (g 0 +
          (((sgn (s.reg sgR) * (matOf d M).charpolyRev.coeff k : ℤ)) : ZMod (2 ^ E.K)))) ∧
        Fr E 128 s s') (cRun E Bo d) := by
  have hfit := E.hfit
  have hlen := E.hlen
  have hK1 := E.hK
  rw [hnf] at hfit
  have hnfK : nfOf d ≤ nfOf d * E.K := Nat.le_mul_of_pos_right _ (by omega)
  have hw : E.eb + nfOf d * E.K < 2 ^ E.w := by omega
  have hfe : (fEiOf d + 1) * E.K ≤ nfOf d * E.K :=
    Nat.mul_le_mul_right _ (by unfold fEiOf nfOf; omega)
  rw [add_mul, one_mul] at hfe
  have hfiw : fEiOf d < 2 ^ E.w := by
    have : fEiOf d ≤ nfOf d := by unfold fEiOf nfOf; omega
    omega
  have h2 : 2 * E.K ≤ nfOf d * E.K := Nat.mul_le_mul_right _ (by unfold nfOf; omega)
  have hKR : ¬ Cl E 128 E.KR := KR_not_Cl le_rfl
  have cl : ∀ {k}, 8 ≤ k → k < 128 → Cl E 128 (r E k) := fun h1 h2 => by rw [Cl_r h2]; omega
  have nr : ∀ {q} {k}, ¬ Cl E 128 q → 8 ≤ k → k < 128 → q ≠ r E k :=
    fun hq h1 h2 e => hq (e ▸ cl h1 h2)
  unfold runP
  simp only [← r_def]
  refine Terminates.seq' (phaseA hB hebR hdR hd hd3 heb (by omega))
    (fun sA hA => ?_) le_rfl
  obtain ⟨hBA, FA, a110, a111, a104, a105, a113, a114, a107, a106⟩ := hA
  have hfi : sA.reg (r E 114) + sA.reg (r E 113) * sA.reg (r E 104) = fEiOf d := by
    rw [a114, a113, a104]; rfl
  refine Terminates.seq' (idxM_spec hBA (cl (by norm_num) (by norm_num)) (cl (by norm_num) (by norm_num))
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (by rw [hfi]; exact hfiw)) (fun sB hB' => ?_)
    (show 3 * sA.reg (r E 113) + 5 + _ ≤ _ by rw [a113])
  obtain ⟨hBB, b112, fB⟩ := hB'
  rw [hfi] at b112
  have pB : ∀ k, 8 ≤ k → k < 128 → k ≠ 112 → k ≠ 115 → sB.reg (r E k) = sA.reg (r E k) :=
    fun k h1 h2 h3 h4 => fB _ (by simp [h2, h3]) (by simp [h2, h4])
  have FB : Fr E 128 s sB := fun q hq => (fB q (nr hq (by norm_num) (by norm_num))
    (nr hq (by norm_num) (by norm_num))).trans (FA q hq)
  have ebB : sB.reg ebR = E.eb := by rw [FB _ hebR, heb]
  refine Terminates.seq' (addrM_spec hBB (cl (by norm_num) (by norm_num)) (cl (by norm_num) (by norm_num))
    (by simp) (by simp) (by simp) (nr hebR (by norm_num) (by norm_num)).symm
    (by rw [ebB, b112]; omega)) (fun sC hC' => ?_)
    (show 3 * sB.reg (r E 112) + 5 + _ ≤ _ by rw [b112])
  obtain ⟨hBC, c109, fC⟩ := hC'
  rw [ebB, b112] at c109
  have pC : ∀ k, 8 ≤ k → k < 128 → k ≠ 109 → k ≠ 115 → sC.reg (r E k) = sB.reg (r E k) :=
    fun k h1 h2 h3 h4 => fC _ (by simp [h2, h3]) (by simp [h2, h4])
  have FC : Fr E 128 s sC := fun q hq => (fC q (nr hq (by norm_num) (by norm_num))
    (nr hq (by norm_num) (by norm_num))).trans (FB q hq)
  refine Terminates.seq' (T_set' hBC (.mov (r E 108) (r E 109)) rfl (cl (by norm_num) (by norm_num))
    (hBC.2.1 _)) (fun sC1 hs => ?_) le_rfl
  obtain ⟨rfl, hBC1⟩ := hs
  refine Terminates.seq' (T_set' hBC1 (.add (r E 108) E.KR) rfl (cl (by norm_num) (by norm_num))
    (Nat.mod_lt _ (Nat.two_pow_pos _))) (fun sD hs => ?_) le_rfl
  obtain ⟨eD, hBD⟩ := hs
  have FD1 : Fr E 128 sC sD := by
    rw [eD]; exact (Fr.setReg (cl (by norm_num) (by norm_num)) _).trans
      (Fr.setReg (cl (by norm_num) (by norm_num)) _)
  have FD : Fr E 128 s sD := FC.trans FD1
  have pD : ∀ k, k < 128 → k ≠ 108 → sD.reg (r E k) = sC.reg (r E k) := by
    intro k h1 h2; rw [eD]; simp [h1, h2]
  have d108 : sD.reg (r E 108) = E.eb + (fEiOf d + 1) * E.K := by
    rw [eD]; simp [Op.sem, c109, hBC.2.2.2.2.2]
    rw [Nat.mod_eq_of_lt (by omega)]; ring
  have vD : ∀ k, 8 ≤ k → k < 128 → k ≠ 108 → k ≠ 109 → k ≠ 112 → k ≠ 115 →
      sD.reg (r E k) = sA.reg (r E k) := by
    intro k h1 h2 h3 h4 h5 h6
    rw [pD k h2 h3, pC k h1 h2 h4 h6, pB k h1 h2 h5 h6]
  have d109 : sD.reg (r E 109) = E.eb + fEiOf d * E.K := by rw [pD 109 (by norm_num) (by norm_num), c109]
  let T := topTC (E := E) d k dR kR hnf hdR hkR
  let P := outerIPA (E := E) d ebR sgR hnf hebR hsgR
  have hCT : T.C sD := by
    refine ⟨show sD.reg dR = d by rw [FD _ hdR, hd], show sD.reg kR = k by rw [FD _ hkR, hk], ?_, ?_, ?_, d108, d109⟩
    · show sD.reg (r E 104) = d + 1
      rw [vD 104 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a104]
    · show sD.reg (r E 110) = 1
      rw [vD 110 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a110]
    · show sD.reg (r E 111) = 0
      rw [vD 111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a111]
  have hctx : P.Ctx T.C sD := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hCT⟩
    · show sD.reg (r E 104) = d + 1
      rw [vD 104 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a104]
    · show sD.reg (r E 105) = d + 2
      rw [vD 105 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a105]
    · show sD.reg (r E 106) = E.eb + 2 * E.K
      rw [vD 106 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a106]
    · show sD.reg (r E 107) = E.eb + 1 * E.K
      rw [vD 107 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), a107,
        one_mul]
    · show sD.reg ebR = E.eb + 0 * E.K
      rw [FD _ hebR, heb]; simp
  have hip := ip_spec P (C := T.C) (fun u u' hu hf => T.C_pres (show 88 + 16 ≤ 104 by norm_num) hu hf)
    (tad_ok T hent) (by intro m a b hm ha hb; exact ⟨hm, ha, hb⟩)
    (by show ¬ fEiOf d ≤ 1; unfold fEiOf; omega) hBD hctx
  refine hip.mono ?_ le_rfl
  rintro s' ⟨hB', hf⟩
  refine ⟨?_, FD.trans (hf.mono (show 88 + 16 ≤ 128 by norm_num))⟩
  have key : iprod (fun m a b => ((outerF M d k m a b : ℤ) : ZMod (2 ^ E.K))) (d + 1) e0 0 (d + 2) 0 =
      (((matOf d M).charpolyRev.coeff k : ℤ) : ZMod (2 ^ E.K)) := by
    rw [coeff_eq_iprod M d k hkd, ← cast_e0]
    exact (iprod_map (Int.castRingHom (ZMod (2 ^ E.K))) _ _ _ 0 (d + 2) 0).symm
  have e1 : P.fZ = 0 := rfl
  have e2 : P.sg = sgR := rfl
  have e3 : P.N = d + 1 := rfl
  have e4 : P.L = d + 2 := rfl
  have e5 : T.d = d := rfl
  have e6 : T.k = k := rfl
  rw [e1, e2, e3, e4, FD _ hsgR] at hB'
  simp only [e5, e6] at hB'
  rw [key] at hB'
  push_cast
  exact hB'
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
variable {E : Env}
theorem cIP_le (A N L : ℕ) :
    cIP E A N L ≤ 150 * (Ku E + E.nf + A + 10) * ((L + 1) * (N + 1) ^ 2) := by
  have hs : cStep E A + 2 ≤ 13 * (Ku E + E.nf + A + 10) := by unfold cStep cAd; omega
  have hinj : cInj E ≤ 7 * (Ku E + E.nf + A + 10) := by unfold cInj cAd; omega
  have hrd : cRead E ≤ 5 * (Ku E + E.nf + A + 10) := by unfold cRead; omega
  have hU : 10 ≤ Ku E + E.nf + A + 10 := by omega
  have hX : N + 1 ≤ (N + 1) ^ 2 := by nlinarith
  have hX1 : 1 ≤ (N + 1) ^ 2 := by nlinarith
  have hP : L + 1 ≤ (L + 1) * (N + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hP1 : 1 ≤ (L + 1) * (N + 1) ^ 2 := by nlinarith
  have hlv : cLevel E A N ≤ 20 * (Ku E + E.nf + A + 10) * (N + 1) ^ 2 := by
    unfold cLevel
    generalize Ku E + E.nf + A + 10 = U at hs hU ⊢
    generalize cStep E A = c at hs ⊢
    have h1 : (N + 1) * (c + 2) ≤ (N + 1) * (13 * U) := Nat.mul_le_mul_left _ hs
    have h2 : (N + 1) * ((1 + (N + 1) * (c + 2)) + 2) ≤ (N + 1) * (3 + (N + 1) * (13 * U)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : 1 * (N + 1) ^ 2 ≤ U * (N + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hfw : cFwd E A N L ≤ 30 * (Ku E + E.nf + A + 10) * ((L + 1) * (N + 1) ^ 2) := by
    unfold cFwd
    generalize Ku E + E.nf + A + 10 = U at hlv hs hU ⊢
    generalize cLevel E A N = c at hlv ⊢
    have h1 : (L + 1) * ((1 + (1 + (1 + c))) + 2) ≤ (L + 1) * (5 + 20 * U * (N + 1) ^ 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : 1 * ((L + 1) * (N + 1) ^ 2) ≤ U * ((L + 1) * (N + 1) ^ 2) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  unfold cIP
  generalize Ku E + E.nf + A + 10 = U at hfw hinj hrd hs hU ⊢
  generalize (L + 1) * (N + 1) ^ 2 = P at hfw hP1 ⊢
  have h3 : 1 * P ≤ U * P := Nat.mul_le_mul_right _ (by omega)
  nlinarith
theorem nfOf_le (d : ℕ) : nfOf d ≤ 3 * (d + 2) ^ 2 := by unfold nfOf; nlinarith
theorem arith_run (Q nf ci co d Bo Kp l : ℕ) (hKp : 2 ≤ Kp) (hl : 1 ≤ l)
    (hQ : Q = 100 * Kp ^ 2 * l) (hnfl : nf ≤ 3 * (d + 2) ^ 2)
    (hin : ci ≤ 150 * (Q + nf + (Bo + Q + 20) + 10) * ((d + 1) * (d + 1) ^ 2))
    (hout : co ≤ 150 * (Q + nf + (ci + Bo + Q + 20 + 10) + 10) * ((d + 2 + 1) * (d + 1 + 1) ^ 2)) :
    15 + ((3 * (d + 3) + 5) + ((3 * (2 + (d + 3) * (d + 1)) + 5) + (1 + (1 + co)))) ≤
      20000000 * (d + 2) ^ 8 * Kp ^ 2 * (l + Bo) := by
  have hD3 : 8 ≤ (d + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (d + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  generalize hW : 2 * Q + nf + Bo + 30 = W
  have hWD : 8 * W ≤ W * (d + 2) ^ 3 := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hD3
  have e2 : (d + 1) * (d + 1) ^ 2 ≤ (d + 2) ^ 3 := by
    rw [show (d + 1) * (d + 1) ^ 2 = (d + 1) ^ 3 by ring]
    exact Nat.pow_le_pow_left (by omega) 3
  have s1 : ci ≤ 150 * W * (d + 2) ^ 3 :=
    hin.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) e2)
  have s2 : Q + nf + (ci + Bo + Q + 20 + 10) + 10 ≤ 153 * W * (d + 2) ^ 3 := by
    nlinarith
  have s3 : (d + 2 + 1) * (d + 1 + 1) ^ 2 ≤ 2 * (d + 2) ^ 3 := by
    rw [show d + 1 + 1 = d + 2 by omega]
    nlinarith
  generalize hY : (d + 2) ^ 3 * (d + 2) ^ 3 = Y
  have s4 : co ≤ 45900 * W * Y := by
    refine hout.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ s2) s3).trans (le_of_eq ?_))
    rw [← hY]; ring
  have hsm : 3 * (d + 3) + 3 * (2 + (d + 3) * (d + 1)) + 30 ≤ 100 * W * Y := by
    have h0 : 3 * (d + 3) + 3 * (2 + (d + 3) * (d + 1)) + 30 ≤ 100 * (d + 2) ^ 3 := by nlinarith
    have h2 : (d + 2) ^ 3 ≤ Y := by rw [← hY]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have h3 : 100 * Y ≤ 100 * W * Y := Nat.mul_le_mul_right Y (by omega)
    omega
  have hX1 : 1 ≤ Kp ^ 2 * (d + 2) ^ 2 * (l + Bo) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hW' : W ≤ 250 * (Kp ^ 2 * (d + 2) ^ 2 * (l + Bo)) := by
    have hK4 : 1 ≤ Kp ^ 2 := by nlinarith
    have hD4 : 1 ≤ (d + 2) ^ 2 := by nlinarith
    have a1 : Kp ^ 2 * l ≤ Kp ^ 2 * (d + 2) ^ 2 * (l + Bo) := by
      calc Kp ^ 2 * l = Kp ^ 2 * 1 * l := by ring
        _ ≤ Kp ^ 2 * (d + 2) ^ 2 * (l + Bo) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hD4) (by omega)
    have a2 : (d + 2) ^ 2 ≤ Kp ^ 2 * (d + 2) ^ 2 * (l + Bo) := by
      calc (d + 2) ^ 2 = 1 * (d + 2) ^ 2 * 1 := by ring
        _ ≤ Kp ^ 2 * (d + 2) ^ 2 * (l + Bo) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hK4) (by omega)
    have a3 : Bo ≤ Kp ^ 2 * (d + 2) ^ 2 * (l + Bo) := by
      calc Bo = 1 * 1 * Bo := by ring
        _ ≤ Kp ^ 2 * (d + 2) ^ 2 * (l + Bo) := Nat.mul_le_mul (Nat.mul_le_mul hK4 hD4) (by omega)
    rw [← hW, hQ]
    have : 100 * Kp ^ 2 * l = 100 * (Kp ^ 2 * l) := by ring
    rw [this]
    omega
  have fin : 46000 * W * Y ≤ 20000000 * (d + 2) ^ 8 * Kp ^ 2 * (l + Bo) := by
    calc 46000 * W * Y ≤ 46000 * (250 * (Kp ^ 2 * (d + 2) ^ 2 * (l + Bo))) * Y := by gcongr
      _ ≤ 20000000 * (d + 2) ^ 8 * Kp ^ 2 * (l + Bo) := by
        rw [← hY]; ring_nf; omega
  have : 46000 * W * Y = 45900 * W * Y + 100 * W * Y := by ring
  omega
theorem cRun_le {Bo d : ℕ} (hnf : E.nf = nfOf d) :
    cRun E Bo d ≤ 20000000 * (d + 2) ^ 8 * (E.K + 2) ^ 2 * (E.cat0.length + E.w + Bo + 2) := by
  have hin := cIP_le (E := E) (cIn E Bo) d d
  have hout := cIP_le (E := E) (cTail E Bo d + 10) (d + 1) (d + 2)
  have hnfl := nfOf_le d
  rw [hnf] at hin hout
  unfold cRun fEiOf cTail
  unfold cTail at hout
  unfold cIn at hin hout ⊢
  have hQ : Ku E = 100 * (E.K + 2) ^ 2 * (E.cat0.length + E.w + 2) := rfl
  generalize Ku E = Q at hin hout hQ ⊢
  generalize cIP E (Bo + Q + 20) d d = ci at hin hout ⊢
  generalize cIP E (ci + Bo + Q + 20 + 10) (d + 1) (d + 2) = co at hout ⊢
  have := arith_run Q (nfOf d) ci co d Bo (E.K + 2) (E.cat0.length + E.w + 2) (by omega) (by omega) hQ hnfl hin hout
  refine this.trans (le_of_eq ?_)
  ring
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
def lbScan (K v u : ℕ) : ℕ → ℕ
  | 0 => K
  | i + 1 => if lbScan K v u i = K ∧ v.testBit i ≠ u.testBit i then i else lbScan K v u i
theorem lbScan_same (K v : ℕ) : ∀ i, lbScan K v v i = K
  | 0 => rfl
  | i + 1 => by simp [lbScan, lbScan_same K v i]
theorem testBit_add_low (v o p i : ℕ) (hi : i < p) :
    (v + 2 ^ p * o).testBit i = v.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have e : 2 ^ p * o = 2 ^ i * (2 * (2 ^ (p - i - 1) * o)) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]; congr 2; omega
  rw [e, Nat.add_mul_div_left _ _ (by positivity)]
  congr 1; simp [Nat.add_mul_mod_self_left]
theorem testBit_add_at (v o p : ℕ) (ho : o % 2 = 1) :
    (v + 2 ^ p * o).testBit p ≠ v.testBit p := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.add_mul_div_left _ _ (by positivity)]
  simp only [ne_eq, decide_eq_decide]
  intro h
  have h1 := h.mp
  have h2 := h.mpr
  omega
theorem lowBit_math (K : ℕ) (a : ZMod (2 ^ K)) (c : ℤ) :
    lbScan K a.val (a + (c : ZMod (2 ^ K))).val K = lowBitZ K c := by
  have hpos : (0 : ℤ) < 2 ^ K := by positivity
  set c' := (c % (2 ^ K : ℤ)).toNat with hc'
  have hcv : ((c : ZMod (2 ^ K))).val = c' := by
    have := ZMod.val_intCast (n := 2 ^ K) c
    push_cast at this
    rw [hc', ← this, Int.toNat_natCast]
  have hc'lt : c' < 2 ^ K := by
    have h1 := Int.emod_lt_of_pos c hpos
    have h2 := Int.emod_nonneg c hpos.ne'
    have h3 : ((c' : ℕ) : ℤ) < ((2 ^ K : ℕ) : ℤ) := by
      rw [hc', Int.toNat_of_nonneg h2]; push_cast; exact h1
    exact_mod_cast h3
  have hu : (a + (c : ZMod (2 ^ K))).val = (a.val + c') % 2 ^ K := by
    rw [ZMod.val_add, hcv]
  rw [hu]
  unfold lowBitZ
  by_cases h0 : c % (2 ^ K : ℤ) = 0
  · have : c' = 0 := by rw [hc', h0]; rfl
    rw [if_pos h0, this, add_zero, Nat.mod_eq_of_lt (ZMod.val_lt a), lbScan_same]
  · rw [if_neg h0]
    have hne : c' ≠ 0 := by
      have h2 := Int.emod_nonneg c hpos.ne'
      rw [hc']; omega
    rw [← hc']
    set p := padicValNat 2 c' with hp
    have hdvd : 2 ^ p ∣ c' := pow_padicValNat_dvd
    set o := c' / 2 ^ p with ho
    have hco : c' = 2 ^ p * o := (Nat.mul_div_cancel' hdvd).symm
    have hodd : o % 2 = 1 := by
      have hn := pow_succ_padicValNat_not_dvd (p := 2) hne
      rw [← hp] at hn
      by_contra h
      apply hn
      rw [hco, pow_succ]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero (by omega))
    have hpK : p < K := by
      have : 2 ^ p ≤ c' := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt this hc'lt)
    set v := a.val
    set u := (v + c') % 2 ^ K
    have hlow : ∀ i, i < p → u.testBit i = v.testBit i := by
      intro i hi
      simp only [u, Nat.testBit_mod_two_pow, show i < K by omega, decide_true, Bool.true_and]
      rw [hco]; exact testBit_add_low v o p i hi
    have hat : v.testBit p ≠ u.testBit p := by
      simp only [u, Nat.testBit_mod_two_pow, hpK, decide_true, Bool.true_and]
      rw [hco]; exact (testBit_add_at v o p hodd).symm
    have s1 : ∀ i, i ≤ p → lbScan K v u i = K := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        simp only [lbScan, ih (by omega), hlow i (by omega), ne_eq, not_true_eq_false, and_false,
          if_false]
    have s2 : ∀ i, p < i → lbScan K v u i = p := by
      intro i hi
      induction i with
      | zero => omega
      | succ i ih =>
        rcases Nat.lt_or_ge p i with h | h
        · simp only [lbScan, ih h]
          rw [if_neg (by omega)]
        · have : i = p := by omega
          subst this
          simp only [lbScan, s1 p le_rfl]
          simp only [true_and, ne_eq, ite_not]
          rw [if_neg hat]
    exact s2 K hpK
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
variable {E : Env}
def Fs (E : Env) (s s' : St NR) : Prop := ∀ q, ¬ Scr E.tb (engScr + E.oscr) q → s'.reg q = s.reg q
theorem Fs.trans {s₁ s₂ s₃ : St NR} (h₁ : Fs E s₁ s₂) (h₂ : Fs E s₂ s₃) : Fs E s₁ s₃ :=
  fun q hq => (h₂ q hq).trans (h₁ q hq)
theorem Fr.fs {hi : ℕ} (hhi : hi ≤ 128) {s s' : St NR} (h : Fr E hi s s') : Fs E s s' :=
  fun q hq => h q (notScr_notCl hhi hq)
theorem r_scr {k : ℕ} (hk : k < 128) : Scr E.tb (engScr + E.oscr) (r E k) := by
  unfold Scr; rw [r_val hk]; simp only [engScr]; omega
theorem Fs.setLow {s : St NR} {k : ℕ} (hk : k < 128) (v : ℕ) :
    Fs E s (CatalyticMatching.Impl.setReg s (r E k) v) := by
  intro q hq; rw [setReg_reg, if_neg (fun e => hq (by rw [e]; exact r_scr hk))]
theorem Base.next0 {s s' : St NR} {g g' : ℕ → ZMod (2 ^ E.K)}
    (hB : Base E s g) (hc : s'.cat = setFields E.cat0 E.eb E.K E.nf g') (ho : s'.out = s.out)
    (hR : RegOK E.w s') (hH : HeadsOK E.x s') (hf : Fs E s s') : Base E s' g' := by
  obtain ⟨hP, -, -, hcat, hout, hK⟩ := hB
  refine ⟨?_, hR, hH, hc, ho.trans hout, ?_⟩
  · refine E.hstab s s' hP hf ?_ ho ?_
    · rw [hc, hcat]; simp
    · intro i hi'
      rw [hc, hcat, getD_setFields_out, getD_setFields_out] <;>
        · have := E.hsz; omega
  · rw [hf _ E.hKR, hK]
theorem Base.setLow {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} (hB : Base E s g) {k : ℕ} (hk : k < 128)
    {v : ℕ} (hv : v < 2 ^ E.w) : Base E (CatalyticMatching.Impl.setReg s (r E k) v) g := by
  refine hB.next0 hB.2.2.2.1 rfl ?_ ?_ (Fs.setLow hk v)
  · intro q; rw [setReg_reg]; split_ifs
    · exact hv
    · exact hB.2.1 q
  · exact ⟨by simpa using hB.2.2.1.1, by simpa using hB.2.2.1.2⟩
theorem T_low {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} (hB : Base E s g) (o : Op NR) {k v : ℕ}
    (hk : k < 128) (ho : o.sem E.x E.w s = CatalyticMatching.Impl.setReg s (r E k) v)
    (hv : v < 2 ^ E.w) :
    Terminates E.x E.w (.op o) s
      (fun s' => s' = CatalyticMatching.Impl.setReg s (r E k) v ∧ Base E s' g) 1 :=
  Terminates.op (by rw [ho]; exact ⟨rfl, hB.setLow hk hv⟩) le_rfl
theorem bitsVal_one (cat : List Bool) (a : ℕ) : bitsVal cat a 1 = bv (cat.getD a false) := by
  rw [bitsVal_eq_sum]; simp
theorem field0_bit (hnf : 1 ≤ E.nf) {g : ℕ → ZMod (2 ^ E.K)} {i : ℕ} (hi : i < E.K) :
    (setFields E.cat0 E.eb E.K E.nf g).getD (E.eb + i) false = (g 0).val.testBit i := by
  have hfit := E.hfit
  have : E.K ≤ E.nf * E.K := Nat.le_mul_of_pos_left _ hnf
  rw [getD_setFields, if_pos ⟨by omega, by omega, by omega⟩]
  rw [show E.eb + i - E.eb = i by omega, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
theorem readBit_spec {L : LibOps} (hL : LibOK L) (hnf : 1 ≤ E.nf) {s : St NR} {g : ℕ → ZMod (2 ^ E.K)}
    (hB : Base E s g) {kd ka kl : ℕ} (hkd : kd < 8) (hka : ka < 8) (hkl : kl < 8) {i : ℕ}
    (hi : i < E.K) (ha : s.reg (r E ka) = E.eb + i) (hl : s.reg (r E kl) = 1) :
    Terminates E.x E.w (L.readBits (r E kd) (r E ka) (r E kl) (E.tb + 8)) s
      (fun s' => Base E s' g ∧ s'.reg (r E kd) = bv ((g 0).val.testBit i) ∧
        ∀ q, q ≠ r E kd → ¬ Scr (E.tb + 8) libScr q → s'.reg q = s.reg q)
      (10 * (2 * E.cat0.length + 3)) := by
  obtain ⟨hP, hR, hH, hcat, hout, hK⟩ := hB
  have hlen : s.cat.length = E.cat0.length := by rw [hcat]; simp
  have htb := E.htb'
  have hw := E.hw
  have hfit := E.hfit
  have hnfK : E.K ≤ E.nf * E.K := Nat.le_mul_of_pos_left _ hnf
  have nlow : ∀ {k}, k < 8 → ¬ Scr (E.tb + 8) libScr (r E k) := by
    intro k hk h; unfold Scr at h; rw [r_val (by omega)] at h; omega
  have h := hL.readBits E.x E.w (r E kd) (r E ka) (r E kl) (E.tb + 8) s
    (by show E.tb + 8 + 8 ≤ 512; omega) (nlow hkd) (nlow hka) (nlow hkl) hR
    (by rw [hl]; have : 4 ≤ 2 ^ (E.w - 2) * 4 := by
          have := Nat.one_le_two_pow (n := E.w - 2); omega
        omega)
    hH.2 (by rw [ha, hl, hlen]; omega)
  refine (Terminates.withInv h hR hH).mono ?_ ?_
  · rintro s' ⟨⟨hd, ⟨hfr, hc, ho⟩, hR', -⟩, -, hH', -⟩
    have hFs : Fs E s s' := by
      intro q hq
      apply hfr
      rintro (rfl | hs)
      · exact hq (r_scr (by omega))
      · apply hq; unfold Scr at hs ⊢; simp only [engScr, libScr] at *; omega
    refine ⟨Base.next0 ⟨hP, hR, hH, hcat, hout, hK⟩ (by rw [hc]; exact hcat) ho hR' hH' hFs, ?_, ?_⟩
    · rw [hd, ha, hl, bitsVal_one, hcat, field0_bit hnf hi]
    · intro q h1 h2; exact hfr q (by rintro (h | h) <;> contradiction)
  · rw [ha, hl]
    have := hH.2; rw [hlen] at this
    omega
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
variable {E : Env}
section Progs
variable (L : LibOps) (ent : EntCode) (O : KOps) (tb : ℕ) (KR ebR dR kR : Reg)
def lbBody : Prog NR :=
  Prog.seq (.op (.mov (rg (tb + 7)) ebR)) (Prog.seq (.op (.add (rg (tb + 7)) (rg (tb + 0)))) (Prog.seq (L.readBits (rg (tb + 3)) (rg (tb + 7)) (rg (tb + 5)) (tb + 8)) (Prog.seq (runP ent O tb KR ebR dR kR (rg (tb + 6))) (Prog.seq (L.readBits (rg (tb + 4)) (rg (tb + 7)) (rg (tb + 5)) (tb + 8)) (Prog.seq (runP ent O tb KR ebR dR kR (rg (tb + 5))) (eqIte (rg (tb + 2)) KR (eqIte (rg (tb + 3)) (rg (tb + 4)) .skip (.op (.mov (rg (tb + 2)) (rg (tb + 0)))))
    .skip))))))
def lbMain : Prog NR :=
  Prog.seq (.op (.clr (rg (tb + 5)))) (Prog.seq (.op (.inc (rg (tb + 5)))) (Prog.seq (.op (.clr (rg (tb + 6)))) (Prog.seq (.op (.mov (rg (tb + 2)) KR)) (Prog.seq (.op (.clr (rg (tb + 0)))) (forUp (rg (tb + 0)) KR (lbBody L ent O tb KR ebR dR kR))))))
end Progs
def cRB (E : Env) : ℕ := 10 * (2 * E.cat0.length + 3)
def cBody (E : Env) (Bo d : ℕ) : ℕ :=
  1 + (1 + (cRB E + (cRun E Bo d + (cRB E + (cRun E Bo d + 5)))))
theorem low_fr {hi : ℕ} {t t' : St NR} (h : Fr E hi t t') {k : ℕ} (hk : k < 8) :
    t'.reg (r E k) = t.reg (r E k) := h _ (by rw [Cl_r (by omega)]; omega)
theorem low_rb {t t' : St NR} {kd : ℕ}
    (h : ∀ q, q ≠ r E kd → ¬ Scr (E.tb + 8) libScr q → t'.reg q = t.reg q) (hkd : kd < 8)
    {k : ℕ} (hk : k < 8) (hne : k ≠ kd) : t'.reg (r E k) = t.reg (r E k) := by
  apply h
  · rw [Ne, r_inj (by omega) (by omega)]; exact hne
  · intro hs; unfold Scr at hs; rw [r_val (by omega)] at hs; simp only [libScr] at hs; omega
theorem body_spec {L : LibOps} (hL : LibOK L) {ent : EntCode} {M : ℕ → ℕ → ℤ} {Bo d k : ℕ}
    (hnf : E.nf = nfOf d) (hent : EntOK E.x E.w ent E.oscr E.Pinv d M Bo)
    {ebR dR kR : Reg} (hebR : ¬ Scr E.tb (engScr + E.oscr) ebR) (hdR : ¬ Scr E.tb (engScr + E.oscr) dR)
    (hkR : ¬ Scr E.tb (engScr + E.oscr) kR) {s0 : St NR} (hd : s0.reg dR = d) (hk : s0.reg kR = k)
    (hkd : k ≤ d) (heb : s0.reg ebR = E.eb) (hd3 : d + 3 < 2 ^ E.w) {g : ℕ → ZMod (2 ^ E.K)}
    (j : ℕ) (hj : j < E.K) (t : St NR)
    (hI : Base E t g ∧ t.reg (r E 2) = lbScan E.K (g 0).val
        (g 0 + (((matOf d M).charpolyRev.coeff k : ℤ) : ZMod (2 ^ E.K))).val j ∧
      t.reg (r E 5) = 1 ∧ t.reg (r E 6) = 0 ∧ Fs E s0 t)
    (h0 : t.reg (r E 0) = j) (hKt : t.reg E.KR = E.K) :
    Terminates E.x E.w (lbBody L ent E.O E.tb E.KR ebR dR kR) t
      (fun t' => (Base E (CatalyticMatching.Impl.setReg t' (r E 0) (j + 1)) g ∧
        (CatalyticMatching.Impl.setReg t' (r E 0) (j + 1)).reg (r E 2) = lbScan E.K (g 0).val
          (g 0 + (((matOf d M).charpolyRev.coeff k : ℤ) : ZMod (2 ^ E.K))).val (j + 1) ∧
        (CatalyticMatching.Impl.setReg t' (r E 0) (j + 1)).reg (r E 5) = 1 ∧
        (CatalyticMatching.Impl.setReg t' (r E 0) (j + 1)).reg (r E 6) = 0 ∧
        Fs E s0 (CatalyticMatching.Impl.setReg t' (r E 0) (j + 1))) ∧
        t'.reg (r E 0) = j ∧ t'.reg E.KR = E.K) (cBody E Bo d) := by
  obtain ⟨hB, h2, h5, h6, hF⟩ := hI
  set c := (matOf d M).charpolyRev.coeff k
  set v := (g 0).val
  set u := (g 0 + ((c : ℤ) : ZMod (2 ^ E.K))).val
  have hnf1 : 1 ≤ E.nf := by rw [hnf]; unfold nfOf; omega
  have hfit := E.hfit
  have hlen := E.hlen
  have hKnf : E.K ≤ E.nf * E.K := Nat.le_mul_of_pos_left _ hnf1
  have nC : ∀ {q}, ¬ Scr E.tb (engScr + E.oscr) q → ¬ Cl E 128 q := fun h => notScr_notCl le_rfl h
  have nlow : ∀ {q} {k'}, ¬ Scr E.tb (engScr + E.oscr) q → k' < 128 → q ≠ r E k' :=
    fun h hk e => h (by rw [e]; exact r_scr hk)
  have l6 : ¬ Cl E 128 (r E 6) := by rw [Cl_r (by norm_num)]; omega
  have l5 : ¬ Cl E 128 (r E 5) := by rw [Cl_r (by norm_num)]; omega
  unfold lbBody
  simp only [← r_def]
  refine Terminates.seq' (T_low hB (.mov (r E 7) ebR) (by norm_num) rfl (hB.2.1 _))
    (fun t1 ht1 => ?_) le_rfl
  obtain ⟨e1, hB1⟩ := ht1
  refine Terminates.seq' (T_low hB1 (.add (r E 7) (r E 0)) (by norm_num) rfl
    (Nat.mod_lt _ (Nat.two_pow_pos _))) (fun t2 ht2 => ?_) le_rfl
  obtain ⟨e2, hB2⟩ := ht2
  have tEb : t.reg ebR = E.eb := by rw [hF _ hebR, heb]
  have v7 : t2.reg (r E 7) = E.eb + j := by
    rw [e2, e1]; simp [tEb, h0]; rw [Nat.mod_eq_of_lt (by omega)]
  have F2 : Fs E t t2 := by rw [e2, e1]; exact (Fs.setLow (by norm_num) _).trans (Fs.setLow (by norm_num) _)
  have w2 : ∀ k', k' < 8 → k' ≠ 7 → t2.reg (r E k') = t.reg (r E k') := by
    intro k' hk' hne; rw [e2, e1]; simp [hne, show k' < 128 by omega]
  refine Terminates.seq' (readBit_spec hL hnf1 hB2 (kd := 3) (ka := 7) (kl := 5) (by norm_num)
    (by norm_num) (by norm_num) hj v7 (by rw [w2 5 (by norm_num) (by norm_num), h5]))
    (fun t3 ht3 => ?_) le_rfl
  obtain ⟨hB3, v3, f3⟩ := ht3
  have F3 : Fs E t t3 := F2.trans (fun q hq => f3 q (nlow hq (by norm_num))
    (fun hs => hq (by unfold Scr at hs ⊢; simp only [engScr, libScr] at *; omega)))
  have w3 : ∀ k', k' < 8 → k' ≠ 7 → k' ≠ 3 → t3.reg (r E k') = t.reg (r E k') := by
    intro k' hk' h7 h3; rw [low_rb f3 (by norm_num) hk' h3, w2 k' hk' h7]
  have tD : ∀ {t' : St NR}, Fs E t t' → t'.reg dR = d := fun h => by rw [h _ hdR, hF _ hdR, hd]
  have tK : ∀ {t' : St NR}, Fs E t t' → t'.reg kR = k := fun h => by rw [h _ hkR, hF _ hkR, hk]
  have tE : ∀ {t' : St NR}, Fs E t t' → t'.reg ebR = E.eb := fun h => by rw [h _ hebR, tEb]
  refine Terminates.seq' (run_spec hnf hent hB3 (nC hebR) (nC hdR) (nC hkR) l6 (tD F3) (tK F3) hkd
    (tE F3) hd3) (fun t4 ht4 => ?_) le_rfl
  obtain ⟨hB4, f4⟩ := ht4
  rw [w3 6 (by norm_num) (by norm_num) (by norm_num), h6] at hB4
  set g1 := Function.update g 0 (g 0 + (((sgn 0 * c : ℤ)) : ZMod (2 ^ E.K)))
  have g10 : g1 0 = g 0 + ((c : ℤ) : ZMod (2 ^ E.K)) := by simp [g1, sgn]
  have F4 : Fs E t t4 := F3.trans (f4.fs le_rfl)
  have w4 : ∀ k', k' < 8 → k' ≠ 7 → k' ≠ 3 → t4.reg (r E k') = t.reg (r E k') := by
    intro k' hk' h7 h3; rw [low_fr f4 hk', w3 k' hk' h7 h3]
  refine Terminates.seq' (readBit_spec hL hnf1 hB4 (kd := 4) (ka := 7) (kl := 5) (by norm_num)
    (by norm_num) (by norm_num) hj (by rw [low_fr f4 (by norm_num), low_rb f3 (by norm_num)
      (by norm_num) (by norm_num), v7]) (by rw [w4 5 (by norm_num) (by norm_num) (by norm_num), h5]))
    (fun t5 ht5 => ?_) le_rfl
  obtain ⟨hB5, v4, f5⟩ := ht5
  rw [g10] at v4
  have F5 : Fs E t t5 := F4.trans (fun q hq => f5 q (nlow hq (by norm_num))
    (fun hs => hq (by unfold Scr at hs ⊢; simp only [engScr, libScr] at *; omega)))
  have w5 : ∀ k', k' < 8 → k' ≠ 7 → k' ≠ 3 → k' ≠ 4 → t5.reg (r E k') = t.reg (r E k') := by
    intro k' hk' h7 h3 h4; rw [low_rb f5 (by norm_num) hk' h4, w4 k' hk' h7 h3]
  have v3' : t5.reg (r E 3) = bv (v.testBit j) := by
    rw [low_rb f5 (by norm_num) (by norm_num) (by norm_num), low_fr f4 (by norm_num), v3]
  refine Terminates.seq' (run_spec hnf hent hB5 (nC hebR) (nC hdR) (nC hkR) l5 (tD F5) (tK F5) hkd
    (tE F5) hd3) (fun t6 ht6 => ?_) le_rfl
  obtain ⟨hB6, f6⟩ := ht6
  have hg : Function.update g1 0 (g1 0 + (((sgn (t5.reg (r E 5)) * c : ℤ)) : ZMod (2 ^ E.K))) = g := by
    rw [w5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h5, g10]
    funext f
    by_cases hf : f = 0
    · subst hf; simp [g1, sgn]
    · simp [g1, hf]
  rw [hg] at hB6
  have F6 : Fs E t t6 := F5.trans (f6.fs le_rfl)
  have w6 : ∀ k', k' < 8 → k' ≠ 7 → k' ≠ 3 → k' ≠ 4 → t6.reg (r E k') = t.reg (r E k') := by
    intro k' hk' h7 h3 h4; rw [low_fr f6 hk', w5 k' hk' h7 h3 h4]
  have v3'' : t6.reg (r E 3) = bv (v.testBit j) := by rw [low_fr f6 (by norm_num), v3']
  have v4' : t6.reg (r E 4) = bv (u.testBit j) := by rw [low_fr f6 (by norm_num), v4]
  have hK6 : t6.reg E.KR = E.K := hB6.2.2.2.2.2
  have r0_6 : t6.reg (r E 0) = j := by rw [w6 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h0]
  have r2_6 : t6.reg (r E 2) = lbScan E.K v u j := by
    rw [w6 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h2]
  have r5_6 : t6.reg (r E 5) = 1 := by
    rw [w6 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h5]
  have r6_6 : t6.reg (r E 6) = 0 := by
    rw [w6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h6]
  have bvinj : ∀ a b : Bool, bv a = bv b ↔ a = b := by decide
  have fin : ∀ t7 : St NR, Base E t7 g → Fs E t6 t7 →
      (∀ k', k' < 8 → k' ≠ 2 → t7.reg (r E k') = t6.reg (r E k')) →
      t7.reg (r E 2) = lbScan E.K v u (j + 1) →
      (Base E (CatalyticMatching.Impl.setReg t7 (r E 0) (j + 1)) g ∧
        (CatalyticMatching.Impl.setReg t7 (r E 0) (j + 1)).reg (r E 2) = lbScan E.K v u (j + 1) ∧
        (CatalyticMatching.Impl.setReg t7 (r E 0) (j + 1)).reg (r E 5) = 1 ∧
        (CatalyticMatching.Impl.setReg t7 (r E 0) (j + 1)).reg (r E 6) = 0 ∧
        Fs E s0 (CatalyticMatching.Impl.setReg t7 (r E 0) (j + 1))) ∧
        t7.reg (r E 0) = j ∧ t7.reg E.KR = E.K := by
    intro t7 hB7 hF7 hw7 h27
    have hj1 : j + 1 < 2 ^ E.w := by have := E.hlen; omega
    refine ⟨⟨hB7.setLow (by norm_num) hj1, ?_, ?_, ?_, ?_⟩, ?_, hB7.2.2.2.2.2⟩
    · simp [h27]
    · simp; rw [hw7 5 (by norm_num) (by norm_num), r5_6]
    · simp; rw [hw7 6 (by norm_num) (by norm_num), r6_6]
    · exact ((hF.trans F6).trans hF7).trans (Fs.setLow (by norm_num) _)
    · rw [hw7 0 (by norm_num) (by norm_num), r0_6]
  have c2 : Cl E 128 (r E 2) ∨ True := Or.inr trivial
  refine (eqIte_spec (B := 3) (fun e => ?_) (fun e => ?_)).mono (fun _ h => h) le_rfl
  · rw [r2_6, hK6] at e
    refine (eqIte_spec (B := 1) (fun e' => ?_) (fun e' => ?_)).mono (fun _ h => h) le_rfl
    · rw [v3'', v4', bvinj] at e'
      refine Terminates.skip (fin t6 hB6 (fun _ _ => rfl) (fun _ _ _ => rfl) ?_)
      rw [r2_6]; simp [lbScan, e, e']
    · rw [v3'', v4', Ne, bvinj] at e'
      refine T_low hB6 (.mov (r E 2) (r E 0)) (by norm_num) rfl (hB6.2.1 _) |>.mono ?_ le_rfl
      rintro t7 ⟨rfl, hB7⟩
      refine fin _ hB7 (Fs.setLow (by norm_num) _) (fun k' hk' hne => ?_) ?_
      · simp [hne, show k' < 128 by omega]
      · simp [lbScan, e, e', r0_6]
  · rw [r2_6, hK6] at e
    refine Terminates.skip (fin t6 hB6 (fun _ _ => rfl) (fun _ _ _ => rfl) ?_)
    rw [r2_6]; simp [lbScan, e]
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl.En
open CatalyticMatching.Impl
variable {E : Env}
theorem lbMain_spec {L : LibOps} (hL : LibOK L) {ent : EntCode} {M : ℕ → ℕ → ℤ} {Bo d k : ℕ}
    (hnf : E.nf = nfOf d) (hent : EntOK E.x E.w ent E.oscr E.Pinv d M Bo)
    {ebR dR kR : Reg} (hebR : ¬ Scr E.tb (engScr + E.oscr) ebR) (hdR : ¬ Scr E.tb (engScr + E.oscr) dR)
    (hkR : ¬ Scr E.tb (engScr + E.oscr) kR) {s : St NR} {g : ℕ → ZMod (2 ^ E.K)} (hB : Base E s g)
    (hd : s.reg dR = d) (hk : s.reg kR = k) (hkd : k ≤ d) (heb : s.reg ebR = E.eb)
    (hd3 : d + 3 < 2 ^ E.w) :
    Terminates E.x E.w (lbMain L ent E.O E.tb E.KR ebR dR kR) s
      (fun s' => Base E s' g ∧ s'.reg (r E 2) = lowBitZ E.K ((matOf d M).charpolyRev.coeff k) ∧
        Fs E s s') (5 + (E.K + 1) * (cBody E Bo d + 2)) := by
  have hnf1 : 1 ≤ E.nf := by rw [hnf]; unfold nfOf; omega
  have hfit := E.hfit
  have hlen := E.hlen
  have hKnf : E.K ≤ E.nf * E.K := Nat.le_mul_of_pos_left _ hnf1
  have hK := hB.2.2.2.2.2
  have nK : ∀ k', k' < 128 → E.KR ≠ r E k' := fun k' hk' e => E.hKR (by rw [e]; exact r_scr hk')
  unfold lbMain
  simp only [← r_def]
  refine Terminates.mono ?_ (fun _ h => h)
    (show 1 + (1 + (1 + (1 + (1 + (E.K + 1) * (cBody E Bo d + 2))))) ≤ _ by omega)
  refine Terminates.seq' (T_low hB (.clr (r E 5)) (by norm_num) rfl (Nat.two_pow_pos _))
    (fun s1 h => ?_) le_rfl
  obtain ⟨rfl, hB1⟩ := h
  refine Terminates.seq' (T_low hB1 (.inc (r E 5)) (by norm_num) rfl (Nat.mod_lt _ (Nat.two_pow_pos _)))
    (fun s2 h => ?_) le_rfl
  obtain ⟨rfl, hB2⟩ := h
  refine Terminates.seq' (T_low hB2 (.clr (r E 6)) (by norm_num) rfl (Nat.two_pow_pos _))
    (fun s3 h => ?_) le_rfl
  obtain ⟨rfl, hB3⟩ := h
  refine Terminates.seq' (T_low hB3 (.mov (r E 2) E.KR) (by norm_num) rfl (hB3.2.1 _))
    (fun s4 h => ?_) le_rfl
  obtain ⟨rfl, hB4⟩ := h
  refine Terminates.seq' (T_low hB4 (.clr (r E 0)) (by norm_num) rfl (Nat.two_pow_pos _))
    (fun s5 h => ?_) le_rfl
  obtain ⟨e5, hB5⟩ := h
  have h16 := two_pow_w (E := E)
  have key := forUpE (x := E.x) (w := E.w) (i := r E 0) (n := E.KR)
    (body := lbBody L ent E.O E.tb E.KR ebR dR kR)
    (fun j t => Base E t g ∧ t.reg (r E 2) = lbScan E.K (g 0).val
        (g 0 + (((matOf d M).charpolyRev.coeff k : ℤ) : ZMod (2 ^ E.K))).val j ∧
      t.reg (r E 5) = 1 ∧ t.reg (r E 6) = 0 ∧ Fs E s t) E.K (cBody E Bo d) (by omega)
    (nK 0 (by norm_num)).symm
    (fun j t hj hI h0 hKt => body_spec hL hnf hent hebR hdR hkR hd hk hkd heb hd3 j hj t hI h0 hKt)
  have F5 : Fs E s s5 := by
    rw [e5]
    exact ((((Fs.setLow (by norm_num) _).trans (Fs.setLow (by norm_num) _)).trans
      (Fs.setLow (by norm_num) _)).trans (Fs.setLow (by norm_num) _)).trans (Fs.setLow (by norm_num) _)
  refine (key s5 ⟨hB5, ?_, ?_, ?_, F5⟩ (by rw [e5]; simp) (by rw [e5]; simp [nK, hK])).mono ?_ le_rfl
  · rw [e5]; simp [nK, hK, lbScan]
  · rw [e5]; have := E.hw; simp; omega
  · rw [e5]; simp
  · rintro t ⟨⟨hBt, h2, -, -, hFt⟩, -, -⟩
    exact ⟨hBt, by rw [h2, lowBit_math], hFt⟩
end CatalyticMatching.Impl.En
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.Impl.En
def mkEng (L : LibOps) (O : KOps) : EngOps where
  size d K := nfOf d * K
  run ent _oscr eb dR kR KR sgR tb := runP ent O tb KR eb dR kR sgR
  lowBit ent _oscr eb dR kR KR out tb :=
    Prog.seq (lbMain L ent O tb KR eb dR kR) (.op (.mov out (rg (tb + 2))))
namespace En
theorem eng_arith (R m D Kp : ℕ) (hD : 2 ≤ D) (hKp : 3 ≤ Kp) (hm : 1 ≤ m)
    (hR : R ≤ 20000000 * D ^ 8 * Kp ^ 2 * m) :
    2 * R + 60 * m + 9 ≤ 1000000 * D ^ 16 * Kp ^ 3 * m := by
  have hD8 : 256 ≤ D ^ 8 := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ D ^ 8 := Nat.pow_le_pow_left hD 8
  have hP : 1 ≤ D ^ 8 * Kp ^ 2 * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : 1000000 * D ^ 16 * Kp ^ 3 * m = 1000000 * (D ^ 8 * Kp) * (D ^ 8 * Kp ^ 2 * m) := by ring
  have h1 : 768 ≤ D ^ 8 * Kp := by nlinarith
  have hmP : m ≤ D ^ 8 * Kp ^ 2 * m := by
    calc m = 1 * 1 * m := by ring
      _ ≤ D ^ 8 * Kp ^ 2 * m := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by nlinarith)) le_rfl
  have hR' : R ≤ 20000000 * (D ^ 8 * Kp ^ 2 * m) := by
    rw [show 20000000 * (D ^ 8 * Kp ^ 2 * m) = 20000000 * D ^ 8 * Kp ^ 2 * m by ring]; exact hR
  rw [e]
  generalize D ^ 8 * Kp ^ 2 * m = P at hP hR' hmP ⊢
  generalize D ^ 8 * Kp = Q at h1 ⊢
  nlinarith
theorem w4_of {d w : ℕ} (h : (d + 2) ^ 3 < 2 ^ w) : 4 ≤ w := by
  by_contra hw
  have h1 : 2 ^ w ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ 3 ≤ (d + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega
theorem d3_of {d w : ℕ} (h : (d + 2) ^ 3 < 2 ^ w) : d + 3 < 2 ^ w := by
  have : (d + 2) ^ 2 ≤ (d + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have : 2 * (d + 2) ≤ (d + 2) ^ 2 := by nlinarith
  omega
def envOf (x : List Bool) (w : ℕ) (Pinv : St NR → Prop) (O : KOps) (hO : KOK O) (oscr tb : ℕ)
    (KR : Reg) (s : St NR) (ebR dR : Reg) (htb : tb + engScr + oscr ≤ NR) (hK : 1 ≤ s.reg KR)
    (hfit : s.reg ebR + nfOf (s.reg dR) * s.reg KR ≤ s.cat.length) (hlen : s.cat.length < 2 ^ w)
    (hw : 4 ≤ w) (hKR : ¬ Scr tb (engScr + oscr) KR)
    (hstab : EngStable Pinv tb (engScr + oscr) (s.reg ebR) (nfOf (s.reg dR) * s.reg KR)) : Env where
  x := x
  w := w
  cat0 := s.cat
  out0 := s.out
  eb := s.reg ebR
  K := s.reg KR
  nf := nfOf (s.reg dR)
  sz := nfOf (s.reg dR) * s.reg KR
  tb := tb
  oscr := oscr
  KR := KR
  Pinv := Pinv
  O := O
  htb := htb
  hK := hK
  hfit := hfit
  hsz := le_rfl
  hlen := hlen
  hw := hw
  hKR := hKR
  hstab := hstab
  hO := hO
end En
theorem mkEng_run (L : LibOps) (O : KOps) (hO : KOK O) : ∀ (x : List Bool) (w : ℕ) (ent : EntCode)
    (oscr : ℕ) (Pinv : St NR → Prop)
    (M : ℕ → ℕ → ℤ) (Bo : ℕ) (eb dR kR KR sgR : Reg) (tb : ℕ) (s : St NR),
    tb + engScr + oscr ≤ NR → (∀ q ∈ [eb, dR, kR, KR, sgR], ¬ Scr tb (engScr + oscr) q) →
    EntOK x w ent oscr Pinv (s.reg dR) M Bo →
    EngStable Pinv tb (engScr + oscr) (s.reg eb) ((mkEng L O).size (s.reg dR) (s.reg KR)) →
    Pinv s → RegOK w s → HeadsOK x s →
    1 ≤ s.reg KR → s.reg eb + (mkEng L O).size (s.reg dR) (s.reg KR) ≤ s.cat.length →
    s.cat.length < 2 ^ w → (s.reg dR + 2) ^ 3 < 2 ^ w → s.reg kR ≤ s.reg dR →
    Terminates x w ((mkEng L O).run ent oscr eb dR kR KR sgR tb) s
      (fun s' => s'.cat = bitsSet s.cat (s.reg eb) (s.reg KR)
          (zadd (s.reg KR) (bitsVal s.cat (s.reg eb) (s.reg KR))
            (sgn (s.reg sgR) * ((matOf (s.reg dR) M).charpolyRev.coeff (s.reg kR)))) ∧
        (∀ q, ¬ Scr tb (engScr + oscr) q → s'.reg q = s.reg q) ∧ s'.out = s.out ∧
        RegOK w s' ∧ HeadsOK x s')
      (engCost (s.reg dR) (s.reg KR) (s.cat.length + w + Bo + 2)) := by
    intro x w ent oscr Pinv M Bo eb dR kR KR sgR tb s htb hregs hent hstab hP hR hH hK hfit hlen hd3 hkd
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hregs
    obtain ⟨heb, hdR, hkR, hKR, hsg⟩ := hregs
    have hw := w4_of hd3
    let E := envOf x w Pinv O hO oscr tb KR s eb dR htb hK hfit hlen hw hKR hstab
    have hfit' : s.reg eb + nfOf (s.reg dR) * s.reg KR ≤ s.cat.length := hfit
    have hB0 : Base E s (fun f => ((bitsVal s.cat (s.reg eb + f * s.reg KR) (s.reg KR) : ℕ) :
        ZMod (2 ^ s.reg KR))) :=
      ⟨hP, hR, hH, (setFields_self _ _ _ _ hfit').symm, rfl, rfl⟩
    have h := run_spec (E := E) (d := s.reg dR) (k := s.reg kR) rfl hent hB0
      (notScr_notCl (E := E) le_rfl heb) (notScr_notCl (E := E) le_rfl hdR)
      (notScr_notCl (E := E) le_rfl hkR) (notScr_notCl (E := E) le_rfl hsg) rfl rfl hkd rfl (d3_of hd3)
    have hc := cRun_le (E := E) (Bo := Bo) (d := s.reg dR) rfl
    have hc2 := eng_arith _ (s.cat.length + w + Bo + 2) (s.reg dR + 2) (s.reg KR + 2) (by omega)
      (by omega) (by omega) hc
    refine h.mono ?_ ?_
    · rintro s' ⟨hB', hf⟩
      obtain ⟨-, hR', hH', hc', ho', -⟩ := hB'
      refine ⟨?_, fun q hq => hf q (notScr_notCl (E := E) le_rfl hq), ho', hR', hH'⟩
      rw [hc']
      have := setFields_final s.cat (s.reg eb) (s.reg KR) (nfOf (s.reg dR)) (by unfold nfOf; omega)
        hfit' (sgn (s.reg sgR) * (matOf (s.reg dR) M).charpolyRev.coeff (s.reg kR))
      rw [← this]
      congr 2
      simp only [zero_mul, add_zero]
      rfl
    · unfold engCost
      omega
theorem mkEng_lowBit (L : LibOps) (O : KOps) (hL : LibOK L) (hO : KOK O) :
    ∀ (x : List Bool) (w : ℕ) (ent : EntCode) (oscr : ℕ) (Pinv : St NR → Prop)
    (M : ℕ → ℕ → ℤ) (Bo : ℕ) (eb dR kR KR out : Reg) (tb : ℕ) (s : St NR),
    tb + engScr + oscr ≤ NR → (∀ q ∈ [eb, dR, kR, KR, out], ¬ Scr tb (engScr + oscr) q) →
    out ∉ [eb, dR, kR, KR] →
    EntOK x w ent oscr Pinv (s.reg dR) M Bo →
    EngStable Pinv tb (engScr + oscr) (s.reg eb) ((mkEng L O).size (s.reg dR) (s.reg KR)) →
    (∀ s s' : St NR, Pinv s → (∀ q, q ≠ out → ¬ Scr tb (engScr + oscr) q → s'.reg q = s.reg q) →
      s'.cat = s.cat → s'.out = s.out → Pinv s') →
    Pinv s → RegOK w s → HeadsOK x s →
    1 ≤ s.reg KR → s.reg eb + (mkEng L O).size (s.reg dR) (s.reg KR) ≤ s.cat.length →
    s.cat.length < 2 ^ w → (s.reg dR + 2) ^ 3 < 2 ^ w → s.reg kR ≤ s.reg dR →
    Terminates x w ((mkEng L O).lowBit ent oscr eb dR kR KR out tb) s
      (fun s' => s'.reg out = lowBitZ (s.reg KR) ((matOf (s.reg dR) M).charpolyRev.coeff (s.reg kR)) ∧
        (∀ q, q ≠ out → ¬ Scr tb (engScr + oscr) q → s'.reg q = s.reg q) ∧
        s'.cat = s.cat ∧ s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s')
      (4 * (s.reg KR + 2) * engCost (s.reg dR) (s.reg KR) (s.cat.length + w + Bo + 2)) := by
    intro x w ent oscr Pinv M Bo eb dR kR KR out tb s htb hregs hout hent hstab _hPo hP hR hH hK
      hfit hlen hd3 hkd
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hregs
    obtain ⟨heb, hdR, hkR, hKR, hos⟩ := hregs
    have hw := w4_of hd3
    let E := envOf x w Pinv O hO oscr tb KR s eb dR htb hK hfit hlen hw hKR hstab
    have hfit' : s.reg eb + nfOf (s.reg dR) * s.reg KR ≤ s.cat.length := hfit
    have hB0 : Base E s (fun f => ((bitsVal s.cat (s.reg eb + f * s.reg KR) (s.reg KR) : ℕ) :
        ZMod (2 ^ s.reg KR))) :=
      ⟨hP, hR, hH, (setFields_self _ _ _ _ hfit').symm, rfl, rfl⟩
    have h := lbMain_spec (E := E) hL (d := s.reg dR) (k := s.reg kR) rfl hent heb hdR hkR hB0 rfl rfl
      hkd rfl (d3_of hd3)
    have hc := cRun_le (E := E) (Bo := Bo) (d := s.reg dR) rfl
    have hr2 : r E 2 = rg (tb + 2) := rfl
    refine Terminates.mono (Terminates.seq' (B₂ := 1) h (fun s' hs' => ?_) le_rfl) (fun _ h => h) ?_
    · obtain ⟨hB', h2, hF⟩ := hs'
      obtain ⟨-, hR', hH', hc', ho', -⟩ := hB'
      refine Terminates.op ?_ le_rfl
      simp only [Op.sem]
      rw [← hr2]
      refine ⟨by rw [setReg_reg, if_pos rfl]; exact h2, ?_, ?_, ho', ?_, hH'⟩
      · intro q hq1 hq2
        rw [setReg_reg, if_neg hq1]; exact hF q hq2
      · rw [setReg_cat, hc']; exact setFields_self _ _ _ _ hfit'
      · intro q; rw [setReg_reg]; split_ifs
        · exact hR' _
        · exact hR' q
    · have := eng_arith (cRun E Bo (s.reg dR)) (s.cat.length + w + Bo + 2) (s.reg dR + 2) (s.reg KR + 2)
        (by omega) (by omega) (by omega) hc
      have hrb : cRB E ≤ 30 * (s.cat.length + w + Bo + 2) := by
        show 10 * (2 * s.cat.length + 3) ≤ _; omega
      have hE : 6 ≤ engCost (s.reg dR) (s.reg KR) (s.cat.length + w + Bo + 2) := by
        unfold engCost; omega
      have hB : cBody E Bo (s.reg dR) + 2 ≤ engCost (s.reg dR) (s.reg KR) (s.cat.length + w + Bo + 2) := by
        unfold cBody; unfold engCost; omega
      show 5 + (s.reg KR + 1) * (cBody E Bo (s.reg dR) + 2) + 1 ≤
        4 * (s.reg KR + 2) * engCost (s.reg dR) (s.reg KR) (s.cat.length + w + Bo + 2)
      generalize engCost (s.reg dR) (s.reg KR) (s.cat.length + w + Bo + 2) = G at hB hE ⊢
      have : (s.reg KR + 1) * (cBody E Bo (s.reg dR) + 2) ≤ (s.reg KR + 1) * G :=
        Nat.mul_le_mul_left _ hB
      have e : 4 * (s.reg KR + 2) * G = (s.reg KR + 1) * G + (3 * s.reg KR + 7) * G := by ring
      have : 6 ≤ (3 * s.reg KR + 7) * G := le_trans hE (Nat.le_mul_of_pos_left _ (by omega))
      omega
theorem mkEng_ok (L : LibOps) (O : KOps) (hL : LibOK L) (hO : KOK O) : EngOK (mkEng L O) where
  size_le d K := by
    show nfOf d * K ≤ 64 * (d + 2) ^ 3 * (K + 1)
    have h1 := nfOf_le d
    have h2 : 3 * (d + 2) ^ 2 ≤ 64 * (d + 2) ^ 3 := by
      have : (d + 2) ^ 2 ≤ (d + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    calc nfOf d * K ≤ (64 * (d + 2) ^ 3) * (K + 1) := Nat.mul_le_mul (h1.trans h2) (by omega)
      _ = 64 * (d + 2) ^ 3 * (K + 1) := rfl
  size_ge d K := by
    show K ≤ nfOf d * K
    exact Nat.le_mul_of_pos_left _ (by unfold nfOf; omega)
  run := mkEng_run L O hO
  lowBit := mkEng_lowBit L O hL hO
end CatalyticMatching.Impl
end


