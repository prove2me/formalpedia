-- Prove2me | solution 1 for IntrinsicCutCost.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:34:32.452889+00:00
-- url     : https://prove2.me/submissions/25bb759a-97b1-4b38-99a7-cb1bb8906fe9

import Mathlib
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum

open IntrinsicCutCost
open Matrix
open scoped ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-! ### Single-qubit Paulis -/

/-- `σ(b) = (-1)^b`. -/
def l33_sg (b : ZMod 2) : ℂ := if b = 1 then -1 else 1

lemma l33_zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  exact this a

lemma l33_sg_add (a b : ZMod 2) : l33_sg (a + b) = l33_sg a * l33_sg b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases l33_zmod2_cases a with rfl | rfl <;> rcases l33_zmod2_cases b with rfl | rfl <;>
    simp [l33_sg, h11]

lemma l33_sg_mul_self (a : ZMod 2) : l33_sg a * l33_sg a = 1 := by
  rcases l33_zmod2_cases a with rfl | rfl <;> simp [l33_sg]

/-- `X^x Z^z` on one qubit: entry `(a, b)` is `[a = b + x] (-1)^{z b}`. -/
def l33_xz (x z : ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => (if ((a : ℕ) : ZMod 2) = ((b : ℕ) : ZMod 2) + x then 1 else 0) *
    l33_sg (z * ((b : ℕ) : ZMod 2))

lemma l33_h11 : (1 : ZMod 2) + 1 = 0 := by decide
lemma l33_hv1 : ZMod.val (1 : ZMod 2) = 1 := rfl
lemma l33_hv0 : ZMod.val (0 : ZMod 2) = 0 := rfl

lemma l33_pauli1_eq (x z : ZMod 2) :
    pauli1 x z = (if x = 1 ∧ z = 1 then Complex.I else 1) • l33_xz x z := by
  ext a b
  rcases l33_zmod2_cases x with rfl | rfl <;> rcases l33_zmod2_cases z with rfl | rfl <;>
    fin_cases a <;> fin_cases b <;> simp [pauli1, l33_xz, l33_sg, l33_h11, l33_hv1, l33_hv0]

lemma l33_xz_mul (x z x' z' : ZMod 2) :
    l33_xz x z * l33_xz x' z' = l33_sg (z * x') • l33_xz (x + x') (z + z') := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rcases l33_zmod2_cases x with rfl | rfl <;> rcases l33_zmod2_cases z with rfl | rfl <;>
    rcases l33_zmod2_cases x' with rfl | rfl <;> rcases l33_zmod2_cases z' with rfl | rfl <;>
    fin_cases a <;> fin_cases b <;> simp [l33_xz, l33_sg, l33_h11]

lemma l33_xz_trace (x z : ZMod 2) :
    Matrix.trace (l33_xz x z) = if x = 0 ∧ z = 0 then 2 else 0 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  rcases l33_zmod2_cases x with rfl | rfl <;> rcases l33_zmod2_cases z with rfl | rfl <;>
    simp [l33_xz, l33_sg, l33_h11] <;> norm_num

lemma l33_sg_sum {ι : Type} (s : Finset ι) (t : ι → ZMod 2) :
    ∏ i ∈ s, l33_sg (t i) = l33_sg (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l33_sg]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, l33_sg_add]

/-! ### Multi-qubit Paulis -/

/-- `X^x Z^z` on all the qubits `D`. -/
def l33_XZ {D : Type} [Fintype D] (v : BinVec D) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  fun a b => ∏ q, l33_xz (v (q, 0)) (v (q, 1)) (a q) (b q)

/-- The phase of `pauliOp v` relative to `l33_XZ v`. -/
def l33_th {D : Type} [Fintype D] (v : BinVec D) : ℂ :=
  ∏ q, (if v (q, 0) = 1 ∧ v (q, 1) = 1 then Complex.I else 1)

lemma l33_pauliOp_eq {D : Type} [Fintype D] (v : BinVec D) :
    pauliOp v = l33_th v • l33_XZ v := by
  ext a b
  simp only [pauliOp, l33_pauli1_eq, Matrix.smul_apply, smul_eq_mul, l33_XZ, l33_th,
    Finset.prod_mul_distrib]

/-- The exponent of the sign in `XZ v * XZ w`. -/
def l33_sv {D : Type} [Fintype D] (v w : BinVec D) : ZMod 2 := ∑ q, v (q, 1) * w (q, 0)

lemma l33_XZ_mul {D : Type} [Fintype D] [DecidableEq D] (v w : BinVec D) :
    l33_XZ v * l33_XZ w = l33_sg (l33_sv v w) • l33_XZ (v + w) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [l33_XZ]
  have h1 : (∑ c : D → Fin 2, (∏ q, l33_xz (v (q, 0)) (v (q, 1)) (a q) (c q)) *
      ∏ q, l33_xz (w (q, 0)) (w (q, 1)) (c q) (b q)) =
      ∏ q, ∑ cq : Fin 2, l33_xz (v (q, 0)) (v (q, 1)) (a q) cq *
        l33_xz (w (q, 0)) (w (q, 1)) cq (b q) := by
    rw [Fintype.prod_sum (fun q (cq : Fin 2) => l33_xz (v (q, 0)) (v (q, 1)) (a q) cq *
        l33_xz (w (q, 0)) (w (q, 1)) cq (b q))]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.prod_mul_distrib]
  rw [h1]
  have h2 : ∀ q, (∑ cq : Fin 2, l33_xz (v (q, 0)) (v (q, 1)) (a q) cq *
        l33_xz (w (q, 0)) (w (q, 1)) cq (b q)) =
      l33_sg (v (q, 1) * w (q, 0)) * l33_xz ((v + w) (q, 0)) ((v + w) (q, 1)) (a q) (b q) := by
    intro q
    rw [← Matrix.mul_apply, l33_xz_mul]
    rfl
  rw [Finset.prod_congr rfl (fun q _ => h2 q), Finset.prod_mul_distrib, l33_sg_sum]
  rfl

lemma l33_xz_trace' (x z : ZMod 2) :
    ∑ a : Fin 2, l33_xz x z a a = if x = 0 ∧ z = 0 then 2 else 0 := l33_xz_trace x z

lemma l33_XZ_trace {D : Type} [Fintype D] [DecidableEq D] (v : BinVec D) :
    Matrix.trace (l33_XZ v) = if v = 0 then (2 : ℂ) ^ Fintype.card D else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag, l33_XZ]
  rw [← Fintype.prod_sum (fun q (aq : Fin 2) => l33_xz (v (q, 0)) (v (q, 1)) aq aq)]
  simp only [l33_xz_trace']
  split_ifs with hv
  · subst hv
    simp
  · obtain ⟨⟨q, i⟩, hq⟩ : ∃ p, v p ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ q)
    rw [if_neg]
    intro h
    fin_cases i
    · exact hq h.1
    · exact hq h.2

lemma l33_XZ_zero {D : Type} [Fintype D] [DecidableEq D] : l33_XZ (0 : BinVec D) = 1 := by
  ext a b
  simp only [l33_XZ, Pi.zero_apply, Matrix.one_apply]
  have h1 : ∀ q, l33_xz 0 0 (a q) (b q) = if a q = b q then 1 else 0 := by
    intro q
    simp only [l33_xz, add_zero, zero_mul, l33_sg, mul_one]
    have hc : ∀ x y : Fin 2, ((x : ℕ) : ZMod 2) = ((y : ℕ) : ZMod 2) ↔ x = y := by decide
    simp only [hc]
    split_ifs <;> simp_all
  simp only [h1]
  split_ifs with hab
  · subst hab; simp
  · obtain ⟨q, hq⟩ : ∃ q, a q ≠ b q := by
      by_contra h; push Not at h; exact hab (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma l33_sv_add_symm {D : Type} [Fintype D] (v w : BinVec D) :
    l33_sv v w + l33_sv w v = symp v w := by
  simp only [l33_sv, symp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma l33_XZ_comm {D : Type} [Fintype D] [DecidableEq D] (v w : BinVec D) (h : symp v w = 0) :
    l33_XZ v * l33_XZ w = l33_XZ w * l33_XZ v := by
  rw [l33_XZ_mul, l33_XZ_mul, add_comm v w]
  congr 1
  have h1 := l33_sv_add_symm v w
  rw [h] at h1
  have h2 : l33_sv v w = l33_sv w v := by
    have : l33_sv v w = - l33_sv w v := eq_neg_of_add_eq_zero_left h1
    rw [this, ZMod.neg_eq_self_mod_two]
  rw [h2]

lemma l33_th_sq {D : Type} [Fintype D] (v : BinVec D) :
    l33_th v * l33_th v = l33_sg (∑ q, v (q, 0) * v (q, 1)) := by
  rw [l33_th, ← Finset.prod_mul_distrib, ← l33_sg_sum]
  apply Finset.prod_congr rfl
  intro q _
  rcases l33_zmod2_cases (v (q, 0)) with h0 | h0 <;> rcases l33_zmod2_cases (v (q, 1)) with h1 | h1 <;>
    simp [h0, h1, l33_sg]

lemma l33_pauliOp_sq {D : Type} [Fintype D] [DecidableEq D] (v : BinVec D) :
    pauliOp v * pauliOp v = 1 := by
  rw [l33_pauliOp_eq, Matrix.smul_mul, Matrix.mul_smul, l33_XZ_mul, smul_smul, smul_smul]
  have hvv : v + v = 0 := by
    funext p
    have : ∀ b : ZMod 2, b + b = 0 := by decide
    exact this (v p)
  rw [hvv, l33_XZ_zero, l33_th_sq, ← l33_sg_add]
  have : ∑ q, v (q, 0) * v (q, 1) + l33_sv v v = 0 := by
    simp only [l33_sv, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro q _
    have : ∀ a b : ZMod 2, a * b + b * a = 0 := by decide
    exact this _ _
  rw [this]
  simp [l33_sg]

lemma l33_pauli1_herm (x z : ZMod 2) (a b : Fin 2) : star (pauli1 x z b a) = pauli1 x z a b := by
  rcases l33_zmod2_cases x with rfl | rfl <;> rcases l33_zmod2_cases z with rfl | rfl <;>
    fin_cases a <;> fin_cases b <;> simp [pauli1, l33_hv1, l33_hv0]

lemma l33_pauliOp_herm {D : Type} [Fintype D] (v : BinVec D) : (pauliOp v)ᴴ = pauliOp v := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliOp, star_prod, l33_pauli1_herm]

lemma l33_pauliOp_comm {D : Type} [Fintype D] [DecidableEq D] (v w : BinVec D) (h : symp v w = 0) :
    pauliOp v * pauliOp w = pauliOp w * pauliOp v := by
  rw [l33_pauliOp_eq, l33_pauliOp_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, l33_XZ_comm v w h, smul_smul, smul_smul, mul_comm (l33_th v)]

/-! ### Ordered products over subsets of a family of matrices -/

/-- `G(e) = ∏_{j : e j = 1} c j`, in index order. -/
def l33_G {n : Type} [Fintype n] [DecidableEq n] {r : ℕ} (c : Fin r → Matrix n n ℂ)
    (e : Fin r → ZMod 2) : Matrix n n ℂ :=
  (List.ofFn fun j => if e j = 1 then c j else 1).prod

lemma l33_G_succ {n : Type} [Fintype n] [DecidableEq n] {r : ℕ} (c : Fin (r + 1) → Matrix n n ℂ)
    (e : Fin (r + 1) → ZMod 2) :
    l33_G c e = (if e 0 = 1 then c 0 else 1) * l33_G (fun j => c j.succ) (fun j => e j.succ) := by
  simp [l33_G, List.ofFn_succ]

lemma l33_sum_cons {M : Type} [AddCommMonoid M] (r : ℕ) (f : (Fin (r + 1) → ZMod 2) → M) :
    ∑ e, f e = ∑ e0 : ZMod 2, ∑ e' : Fin r → ZMod 2, f (Fin.cons e0 e') := by
  rw [← (Fin.consEquiv (fun _ => ZMod 2)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma l33_sum_zmod2 {M : Type} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := Fin.sum_univ_two f

lemma l33_G_cons {n : Type} [Fintype n] [DecidableEq n] {r : ℕ} (c : Fin (r + 1) → Matrix n n ℂ)
    (x : ZMod 2) (e' : Fin r → ZMod 2) :
    l33_G c (Fin.cons x e') = (if x = 1 then c 0 else 1) * l33_G (fun j => c j.succ) e' := by
  rw [l33_G_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma l33_expand {n : Type} [Fintype n] [DecidableEq n] (r : ℕ) (c : Fin r → Matrix n n ℂ) :
    (List.ofFn fun j => (1 / 2 : ℂ) • (1 + c j)).prod =
      ((2 : ℂ) ^ r)⁻¹ • ∑ e : Fin r → ZMod 2, l33_G c e := by
  induction r with
  | zero => simp [l33_G]
  | succ r ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun j => c j.succ), l33_sum_cons, l33_sum_zmod2]
    simp only [l33_G_cons]
    have h10 : ¬ ((0 : ZMod 2) = 1) := by decide
    simp only [if_neg h10, if_pos rfl, one_mul]
    rw [← Finset.mul_sum]
    set S := ∑ e' : Fin r → ZMod 2, l33_G (fun j => c j.succ) e'
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.one_mul, pow_succ,
      mul_inv]
    congr 1
    ring

lemma l33_G_mul {n : Type} [Fintype n] [DecidableEq n] (r : ℕ) (c : Fin r → Matrix n n ℂ)
    (hcomm : ∀ i j, c i * c j = c j * c i) (hsq : ∀ i, c i * c i = 1) (e e' : Fin r → ZMod 2) :
    l33_G c e * l33_G c e' = l33_G c (e + e') := by
  induction r with
  | zero => simp [l33_G]
  | succ r ih =>
    rw [l33_G_succ, l33_G_succ, l33_G_succ c (e + e')]
    have hc : Commute (if e' 0 = 1 then c 0 else 1) (l33_G (fun j => c j.succ) fun j => e j.succ) := by
      apply Commute.list_prod_right
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      by_cases h1 : e' 0 = 1 <;> by_cases h2 : e j.succ = 1 <;> simp only [h1, h2, if_true, if_false]
      · exact hcomm _ _
      · exact Commute.one_right _
      · exact Commute.one_left _
      · exact Commute.one_left _
    rw [mul_assoc, ← mul_assoc (l33_G _ _), hc.eq.symm, mul_assoc, ← mul_assoc,
      ih (fun j => c j.succ) (fun i j => hcomm _ _) (fun i => hsq _)]
    congr 1
    simp only [Pi.add_apply]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases l33_zmod2_cases (e 0) with h0 | h0 <;> rcases l33_zmod2_cases (e' 0) with h0' | h0' <;>
      simp [h0, h0', h11, hsq]

lemma l33_G_herm {n : Type} [Fintype n] [DecidableEq n] (r : ℕ) (c : Fin r → Matrix n n ℂ)
    (hcomm : ∀ i j, c i * c j = c j * c i) (hh : ∀ i, (c i)ᴴ = c i) (e : Fin r → ZMod 2) :
    (l33_G c e)ᴴ = l33_G c e := by
  induction r with
  | zero => simp [l33_G]
  | succ r ih =>
    rw [l33_G_succ, Matrix.conjTranspose_mul, ih (fun j => c j.succ) (fun i j => hcomm _ _)
      (fun i => hh _)]
    have hc : Commute (if e 0 = 1 then c 0 else 1) (l33_G (fun j => c j.succ) fun j => e j.succ) := by
      apply Commute.list_prod_right
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      by_cases h1 : e 0 = 1 <;> by_cases h2 : e j.succ = 1 <;> simp only [h1, h2, if_true, if_false]
      · exact hcomm _ _
      · exact Commute.one_right _
      · exact Commute.one_left _
      · exact Commute.one_left _
    have hite : (if e 0 = 1 then c 0 else 1)ᴴ = (if e 0 = 1 then c 0 else 1) := by
      split_ifs
      · exact hh 0
      · exact Matrix.conjTranspose_one
    rw [hite]
    exact hc.eq.symm

/-! ### `XZ`-form operators -/

/-- `M` is a scalar multiple of `X^x Z^z` for the binary vector `v`. -/
def l33_IsXZ {D : Type} [Fintype D] (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) (v : BinVec D) : Prop :=
  ∃ c : ℂ, M = c • l33_XZ v

lemma l33_IsXZ_one {D : Type} [Fintype D] [DecidableEq D] :
    l33_IsXZ (1 : Matrix (D → Fin 2) (D → Fin 2) ℂ) 0 :=
  ⟨1, by rw [l33_XZ_zero, one_smul]⟩

lemma l33_IsXZ_mul {D : Type} [Fintype D] [DecidableEq D] {M N : Matrix (D → Fin 2) (D → Fin 2) ℂ}
    {v w : BinVec D} (hM : l33_IsXZ M v) (hN : l33_IsXZ N w) : l33_IsXZ (M * N) (v + w) := by
  obtain ⟨c, rfl⟩ := hM
  obtain ⟨c', rfl⟩ := hN
  refine ⟨c * c' * l33_sg (l33_sv v w), ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, l33_XZ_mul, smul_smul, smul_smul]
  try ring_nf

lemma l33_IsXZ_G {D : Type} [Fintype D] [DecidableEq D] (r : ℕ)
    (c : Fin r → Matrix (D → Fin 2) (D → Fin 2) ℂ) (b : Fin r → BinVec D)
    (hc : ∀ j, l33_IsXZ (c j) (b j)) (e : Fin r → ZMod 2) :
    l33_IsXZ (l33_G c e) (∑ j, e j • b j) := by
  induction r with
  | zero => simpa [l33_G] using l33_IsXZ_one
  | succ r ih =>
    rw [l33_G_succ, Fin.sum_univ_succ]
    apply l33_IsXZ_mul
    · rcases l33_zmod2_cases (e 0) with h | h
      · rw [h, if_neg (by decide), zero_smul]
        exact l33_IsXZ_one
      · rw [h, if_pos rfl, one_smul]
        exact hc 0
    · exact ih (fun j => c j.succ) (fun j => b j.succ) (fun j => hc j.succ) (fun j => e j.succ)

lemma l33_IsXZ_trace {D : Type} [Fintype D] [DecidableEq D] {M : Matrix (D → Fin 2) (D → Fin 2) ℂ}
    {v : BinVec D} (hM : l33_IsXZ M v) (hv : v ≠ 0) : Matrix.trace M = 0 := by
  obtain ⟨c, rfl⟩ := hM
  rw [Matrix.trace_smul, l33_XZ_trace, if_neg hv, smul_zero]

/-! ### Partial traces and embeddings -/

/-- Splitting a configuration into its parts on `U` and off `U`. -/
noncomputable def l33_split {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) :
    (D → Fin 2) ≃ ((↥U → Fin 2) × ({x : D // x ∉ U} → Fin 2)) where
  toFun x := (restrictCfg U x, fun q => x q)
  invFun p := glueCfg U p.1 p.2
  left_inv x := by
    funext q
    simp only [glueCfg, restrictCfg]
    split_ifs <;> rfl
  right_inv p := by
    obtain ⟨a, c⟩ := p
    refine Prod.ext ?_ ?_
    · funext ⟨q, hq⟩
      simp [glueCfg, restrictCfg, hq]
    · funext ⟨q, hq⟩
      simp [glueCfg, hq]

lemma l33_restrict_glue {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) (a : ↥U → Fin 2)
    (c : {x : D // x ∉ U} → Fin 2) : restrictCfg U (glueCfg U a c) = a := by
  funext ⟨q, hq⟩
  simp [glueCfg, restrictCfg, hq]

lemma l33_glue_out {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) (a : ↥U → Fin 2)
    (c : {x : D // x ∉ U} → Fin 2) (q : D) (hq : q ∉ U) : glueCfg U a c q = c ⟨q, hq⟩ := by
  simp [glueCfg, hq]

lemma l33_glue_in {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) (a : ↥U → Fin 2)
    (c : {x : D // x ∉ U} → Fin 2) (q : D) (hq : q ∈ U) : glueCfg U a c q = a ⟨q, hq⟩ := by
  simp [glueCfg, hq]

lemma l33_ptrace_add {D : Type} [Fintype D] [DecidableEq D] (U : Finset D)
    (A B : Matrix (D → Fin 2) (D → Fin 2) ℂ) : ptrace U (A + B) = ptrace U A + ptrace U B := by
  ext a b
  simp [ptrace, Finset.sum_add_distrib]

lemma l33_ptrace_smul {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) (c : ℂ)
    (A : Matrix (D → Fin 2) (D → Fin 2) ℂ) : ptrace U (c • A) = c • ptrace U A := by
  ext a b
  simp [ptrace, Finset.mul_sum]

lemma l33_ptrace_sum {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) {ι : Type}
    (s : Finset ι) (A : ι → Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    ptrace U (∑ i ∈ s, A i) = ∑ i ∈ s, ptrace U (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext a b
    simp [ptrace]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, l33_ptrace_add, ih]

lemma l33_trace_ptrace {D : Type} [Fintype D] [DecidableEq D] (U : Finset D)
    (A : Matrix (D → Fin 2) (D → Fin 2) ℂ) : Matrix.trace (ptrace U A) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag, ptrace]
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (l33_split U).symm (fun x => A x x))

lemma l33_ptrace_herm {D : Type} [Fintype D] [DecidableEq D] (U : Finset D)
    (A : Matrix (D → Fin 2) (D → Fin 2) ℂ) (hA : A.IsHermitian) : (ptrace U A).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, ptrace, star_sum]
  apply Finset.sum_congr rfl
  intro c _
  have := congrFun (congrFun hA (glueCfg U a c)) (glueCfg U b c)
  simpa [Matrix.conjTranspose_apply] using this

lemma l33_ptrace_embed {D : Type} [Fintype D] [DecidableEq D] (U : Finset D)
    (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ) :
    ptrace U (embedOp U A) = ((2 : ℂ) ^ Fintype.card {x : D // x ∉ U}) • A := by
  ext a b
  simp only [ptrace, embedOp, Matrix.smul_apply, smul_eq_mul]
  have h : ∀ c : {x : D // x ∉ U} → Fin 2, (∀ w, w ∉ U → glueCfg U a c w = glueCfg U b c w) := by
    intro c w hw
    rw [l33_glue_out U a c w hw, l33_glue_out U b c w hw]
  calc _ = ∑ c : {x : D // x ∉ U} → Fin 2, A a b := by
        apply Finset.sum_congr rfl
        intro c _
        rw [if_pos (h c), l33_restrict_glue, l33_restrict_glue]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

lemma l33_inner {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) (x z : D → Fin 2)
    (a' : ↥U → Fin 2) (P Q : ℂ) (hxz : ∀ w ∉ U, x w = z w) :
    ∑ c' : {x : D // x ∉ U} → Fin 2, (if ∀ w ∉ U, x w = glueCfg U a' c' w then P else 0) *
      (if ∀ w ∉ U, glueCfg U a' c' w = z w then Q else 0) = P * Q := by
  have h1 : ∀ w ∉ U, x w = glueCfg U a' (fun q => x q) w := by
    intro w hw
    rw [l33_glue_out U a' _ w hw]
  have h2 : ∀ w ∉ U, glueCfg U a' (fun q => x q) w = z w := by
    intro w hw
    rw [l33_glue_out U a' _ w hw]
    exact hxz w hw
  rw [Fintype.sum_eq_single (fun q : {x : D // x ∉ U} => x q)]
  · rw [if_pos h1, if_pos h2]
  · intro c' hc'
    rw [if_neg, zero_mul]
    intro h
    apply hc'
    funext ⟨q, hq⟩
    rw [h q hq, l33_glue_out U a' c' q hq]

lemma l33_embed_mul {D : Type} [Fintype D] [DecidableEq D] (U : Finset D)
    (A B : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ) :
    embedOp U A * embedOp U B = embedOp U (A * B) := by
  ext x z
  rw [Matrix.mul_apply, ← (l33_split U).symm.sum_comp, Fintype.sum_prod_type]
  simp only [l33_split, Equiv.coe_fn_symm_mk, embedOp, l33_restrict_glue]
  by_cases hxz : ∀ w ∉ U, x w = z w
  · rw [if_pos hxz, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a' _
    exact l33_inner U x z a' _ _ hxz
  · rw [if_neg hxz]
    apply Finset.sum_eq_zero
    intro a' _
    apply Finset.sum_eq_zero
    intro c' _
    by_cases h1 : ∀ w ∉ U, x w = glueCfg U a' c' w
    · rw [if_pos h1, if_neg, mul_zero]
      intro h2
      exact hxz (fun w hw => (h1 w hw).trans (h2 w hw))
    · rw [if_neg h1, zero_mul]

/-- Restriction of a binary vector to the qubits of `U`. -/
def l33_res {D : Type} (U : Finset D) (v : BinVec D) : BinVec ↥U := fun p => v (p.1.1, p.2)

lemma l33_xz00 (a b : Fin 2) : l33_xz 0 0 a b = if a = b then 1 else 0 := by
  have hc : ∀ x y : Fin 2, ((x : ℕ) : ZMod 2) = ((y : ℕ) : ZMod 2) ↔ x = y := by decide
  simp only [l33_xz, add_zero, zero_mul, l33_sg, hc]
  split_ifs <;> simp_all

lemma l33_XZ_embed {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) (v : BinVec D)
    (hv : ∀ q, q ∉ U → v (q, 0) = 0 ∧ v (q, 1) = 0) :
    l33_XZ v = embedOp U (l33_XZ (l33_res U v)) := by
  ext x y
  simp only [l33_XZ, embedOp, l33_res, restrictCfg]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun q => q ∈ U)]
  have hout : ∀ q : {q // q ∉ U}, l33_xz (v (q.1, 0)) (v (q.1, 1)) (x q) (y q) =
      if x q = y q then 1 else 0 := by
    intro q
    rw [(hv q.1 q.2).1, (hv q.1 q.2).2, l33_xz00]
  simp only [hout]
  by_cases h : ∀ w ∉ U, x w = y w
  · rw [if_pos h]
    have h1 : ∏ q : {q // q ∉ U}, (if x q = y q then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one (fun q _ => if_pos (h q.1 q.2))
    rw [h1, mul_one]
    convert rfl
  · rw [if_neg h]
    push Not at h
    obtain ⟨w, hw, hne⟩ := h
    have h1 : ∏ q : {q // q ∉ U}, (if x q = y q then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨w, hw⟩ : {q // q ∉ U})) (if_neg hne)
    rw [h1, mul_zero]

lemma l33_ptrace_XZ_out {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) (v : BinVec D)
    (hv : ∃ q, q ∉ U ∧ ¬ (v (q, 0) = 0 ∧ v (q, 1) = 0)) : ptrace U (l33_XZ v) = 0 := by
  obtain ⟨q0, hq0U, hq0⟩ := hv
  ext a b
  simp only [ptrace, l33_XZ, Matrix.zero_apply]
  have hsplit : ∀ c : {x : D // x ∉ U} → Fin 2,
      (∏ q, l33_xz (v (q, 0)) (v (q, 1)) (glueCfg U a c q) (glueCfg U b c q)) =
        (∏ q : {q // q ∈ U}, l33_xz (v (q.1, 0)) (v (q.1, 1)) (a q) (b q)) *
          ∏ q : {q // q ∉ U}, l33_xz (v (q.1, 0)) (v (q.1, 1)) (c q) (c q) := by
    intro c
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun q => q ∈ U)]
    have e1 : ∀ q : {q // q ∈ U}, l33_xz (v (q.1, 0)) (v (q.1, 1)) (glueCfg U a c q.1)
        (glueCfg U b c q.1) = l33_xz (v (q.1, 0)) (v (q.1, 1)) (a q) (b q) := by
      intro q
      rw [l33_glue_in U a c q.1 q.2, l33_glue_in U b c q.1 q.2]
    have e2 : ∀ q : {q // q ∉ U}, l33_xz (v (q.1, 0)) (v (q.1, 1)) (glueCfg U a c q.1)
        (glueCfg U b c q.1) = l33_xz (v (q.1, 0)) (v (q.1, 1)) (c q) (c q) := by
      intro q
      rw [l33_glue_out U a c q.1 q.2, l33_glue_out U b c q.1 q.2]
    simp only [e1, e2]
    convert rfl
  simp only [hsplit, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (q : {q // q ∉ U}) (cq : Fin 2) =>
    l33_xz (v (q.1, 0)) (v (q.1, 1)) cq cq)]
  simp only [l33_xz_trace']
  rw [Finset.prod_eq_zero (Finset.mem_univ (⟨q0, hq0U⟩ : {q // q ∉ U})) (by rw [if_neg hq0]),
    mul_zero]

/-! ### Entropy of a scaled projector -/

lemma l33_entropy {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (μ : ℝ) (hμ : 0 < μ) (hsq : A * A = (μ : ℂ) • A) (htr : A.trace = 1) :
    vnEntropy A = - Real.log μ / Real.log 2 := by
  unfold vnEntropy
  rw [dif_pos hA]
  congr 1
  have hev : ∀ i, hA.eigenvalues i = 0 ∨ hA.eigenvalues i = μ := by
    intro i
    set v : n → ℂ := ⇑(hA.eigenvectorBasis i) with hvdef
    set l := hA.eigenvalues i with hl
    have h1 : A *ᵥ v = (l : ℂ) • v := by
      rw [hvdef, hA.mulVec_eigenvectorBasis i]
      ext k
      simp [Complex.real_smul, hl]
    have h2 : A *ᵥ (A *ᵥ v) = (μ : ℂ) • (A *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, hsq, Matrix.smul_mulVec]
    rw [h1, Matrix.mulVec_smul, h1, smul_smul, smul_smul] at h2
    have hv : v ≠ 0 := by
      intro h0
      have hn := (hA.eigenvectorBasis).orthonormal.1 i
      have : hA.eigenvectorBasis i = 0 := by
        ext k
        have := congrFun h0 k
        simpa [hvdef] using this
      rw [this, norm_zero] at hn
      exact zero_ne_one hn
    have h3 : ((l : ℂ) * l - μ * l) • v = 0 := by
      rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · have h5 : (l : ℂ) * (l - μ) = 0 := by linear_combination h4
      rcases mul_eq_zero.mp h5 with h6 | h6
      · left; exact_mod_cast h6
      · right
        have : (l : ℂ) = μ := sub_eq_zero.mp h6
        exact_mod_cast this
    · exact absurd h4 hv
  have hsum : ∑ i, hA.eigenvalues i = 1 := by
    have h := hA.trace_eq_sum_eigenvalues
    rw [htr] at h
    have h' : ((∑ i, hA.eigenvalues i : ℝ) : ℂ) = 1 := by
      rw [h]
      push_cast
      rfl
    exact_mod_cast h'
  have hterm : ∀ i, Real.negMulLog (hA.eigenvalues i) =
      hA.eigenvalues i / μ * Real.negMulLog μ := by
    intro i
    rcases hev i with h | h <;> rw [h]
    · simp
    · field_simp
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_mul, ← Finset.sum_div, hsum,
    Real.negMulLog]
  field_simp

/-! ### The stabilizer group of the check list -/

lemma l33_embed_smul {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) (c : ℂ)
    (M : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ) : embedOp U (c • M) = c • embedOp U M := by
  ext x y
  simp only [embedOp, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma l33_check_IsXZ {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (j : Fin C.r) :
    l33_IsXZ (C.check j) (C.bin j) :=
  ⟨(if C.sign j = 1 then (-1 : ℂ) else 1) * l33_th (C.bin j), by
    rw [PauliList.check, l33_pauliOp_eq, smul_smul]⟩

lemma l33_check_comm {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (i j : Fin C.r) : C.check i * C.check j = C.check j * C.check i := by
  simp only [PauliList.check, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    l33_pauliOp_comm _ _ (hC i j), mul_comm]

lemma l33_check_sq {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (j : Fin C.r) :
    C.check j * C.check j = 1 := by
  simp only [PauliList.check, Matrix.smul_mul, Matrix.mul_smul, smul_smul, l33_pauliOp_sq]
  split_ifs <;> simp

lemma l33_check_herm {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (j : Fin C.r) :
    (C.check j)ᴴ = C.check j := by
  simp only [PauliList.check, Matrix.conjTranspose_smul, l33_pauliOp_herm]
  split_ifs <;> simp

lemma l33_proj0 {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) :
    C.proj 0 = ((2 : ℂ) ^ C.r)⁻¹ • ∑ e, l33_G C.check e := by
  rw [PauliList.proj, ← l33_expand]
  congr 1
  apply List.ofFn_inj.mpr
  funext j
  have h10 : ¬ ((0 : ZMod 2) = 1) := by decide
  simp [h10]

/-- The binary vector of the group element `G(e)`. -/
def l33_g {D : Type} [Fintype D] (C : PauliList D) (e : Fin C.r → ZMod 2) : BinVec D :=
  ∑ j, e j • C.bin j

lemma l33_g_add {D : Type} [Fintype D] (C : PauliList D) (e e' : Fin C.r → ZMod 2) :
    l33_g C (e + e') = l33_g C e + l33_g C e' := by
  simp only [l33_g, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma l33_G_IsXZ {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (e : Fin C.r → ZMod 2) :
    l33_IsXZ (l33_G C.check e) (l33_g C e) :=
  l33_IsXZ_G C.r C.check C.bin (l33_check_IsXZ C) e

lemma l33_g_inj {D : Type} [Fintype D] (C : PauliList D) (hI : C.Indep)
    {e : Fin C.r → ZMod 2} (h : l33_g C e = 0) : e = 0 := by
  have := Fintype.linearIndependent_iff.mp hI e h
  funext j
  exact this j

lemma l33_G_zero {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) :
    l33_G C.check 0 = 1 := by
  have h10 : ¬ ((0 : ZMod 2) = 1) := by decide
  simp [l33_G, h10]

lemma l33_card_fun (D : Type) [Fintype D] [DecidableEq D] :
    Fintype.card (D → Fin 2) = 2 ^ Fintype.card D := by
  simp [Fintype.card_fun]

lemma l33_trace_proj0 {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hI : C.Indep) :
    (C.proj 0).trace = ((2 : ℂ) ^ C.r)⁻¹ * 2 ^ Fintype.card D := by
  rw [l33_proj0, Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_single 0]
  · rw [l33_G_zero, Matrix.trace_one, l33_card_fun, smul_eq_mul]
    push_cast
    rfl
  · intro e _ he
    exact l33_IsXZ_trace (l33_G_IsXZ C e) (fun h => he (l33_g_inj C hI h))
  · simp

lemma l33_proj0_sq {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting) :
    C.proj 0 * C.proj 0 = C.proj 0 := by
  rw [l33_proj0, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul_sum]
  simp only [l33_G_mul C.r C.check (l33_check_comm C hC) (l33_check_sq C)]
  have h1 : ∀ e : Fin C.r → ZMod 2, ∑ e' : Fin C.r → ZMod 2, l33_G C.check (e + e') =
      ∑ f, l33_G C.check f := fun e => Equiv.sum_comp (Equiv.addLeft e) _
  simp only [h1, Finset.sum_const, Finset.card_univ]
  have hc : Fintype.card (Fin C.r → ZMod 2) = 2 ^ C.r := by simp [Fintype.card_fun, ZMod.card]
  rw [hc, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  push_cast
  field_simp

lemma l33_proj0_herm {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting) :
    (C.proj 0).IsHermitian := by
  rw [l33_proj0]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [l33_G_herm C.r C.check (l33_check_comm C hC) (l33_check_herm C)]
  congr 1
  simp [star_inv₀]

/-! ### Reduced states of the code state -/

/-- The group elements supported in `V`. -/
def l33_EV {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (V : Finset D) :
    Finset (Fin C.r → ZMod 2) :=
  Finset.univ.filter (fun e => ∀ q, q ∉ V → l33_g C e (q, 0) = 0 ∧ l33_g C e (q, 1) = 0)

lemma l33_EV_add {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (V : Finset D)
    {e e' : Fin C.r → ZMod 2} (he : e ∈ l33_EV C V) (he' : e' ∈ l33_EV C V) :
    e + e' ∈ l33_EV C V := by
  simp only [l33_EV, Finset.mem_filter, Finset.mem_univ, true_and] at he he' ⊢
  intro q hq
  rw [l33_g_add]
  simp only [Pi.add_apply, (he q hq).1, (he q hq).2, (he' q hq).1, (he' q hq).2, add_zero,
    and_self]

/-- The normalized reduced operator of `G(e)` on `V`. -/
noncomputable def l33_H {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (V : Finset D)
    (e : Fin C.r → ZMod 2) : Matrix (↥V → Fin 2) (↥V → Fin 2) ℂ :=
  ((2 : ℂ) ^ Fintype.card {x : D // x ∉ V})⁻¹ • ptrace V (l33_G C.check e)

lemma l33_G_embed {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (V : Finset D)
    (e : Fin C.r → ZMod 2) (he : e ∈ l33_EV C V) :
    l33_G C.check e = embedOp V (l33_H C V e) := by
  obtain ⟨c, hc⟩ := l33_G_IsXZ C e
  have hsupp := (Finset.mem_filter.mp he).2
  have h1 : l33_G C.check e = embedOp V (c • l33_XZ (l33_res V (l33_g C e))) := by
    rw [hc, l33_XZ_embed V _ hsupp, l33_embed_smul]
  have h2 : l33_H C V e = c • l33_XZ (l33_res V (l33_g C e)) := by
    rw [l33_H, h1, l33_ptrace_embed, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero),
      one_smul]
  rw [h2]
  exact h1

lemma l33_ptrace_G_out {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (V : Finset D)
    (e : Fin C.r → ZMod 2) (he : e ∉ l33_EV C V) : ptrace V (l33_G C.check e) = 0 := by
  obtain ⟨c, hc⟩ := l33_G_IsXZ C e
  rw [hc, l33_ptrace_smul, l33_ptrace_XZ_out, smul_zero]
  simp only [l33_EV, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at he
  obtain ⟨q, hq, h⟩ := he
  exact ⟨q, hq, h⟩

lemma l33_ptrace_G_in {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (V : Finset D)
    (e : Fin C.r → ZMod 2) :
    ptrace V (l33_G C.check e) = ((2 : ℂ) ^ Fintype.card {x : D // x ∉ V}) • l33_H C V e := by
  rw [l33_H, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

lemma l33_H_mul {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (V : Finset D) {e e' : Fin C.r → ZMod 2} (he : e ∈ l33_EV C V) (he' : e' ∈ l33_EV C V) :
    l33_H C V e * l33_H C V e' = l33_H C V (e + e') := by
  have h1 : embedOp V (l33_H C V e * l33_H C V e') = embedOp V (l33_H C V (e + e')) := by
    rw [← l33_embed_mul, ← l33_G_embed C V e he, ← l33_G_embed C V e' he',
      l33_G_mul C.r C.check (l33_check_comm C hC) (l33_check_sq C),
      l33_G_embed C V (e + e') (l33_EV_add C V he he')]
  have h2 := congrArg (ptrace V) h1
  rw [l33_ptrace_embed, l33_ptrace_embed] at h2
  exact smul_right_injective _ (pow_ne_zero _ two_ne_zero) h2

lemma l33_ptrace_proj0 {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (V : Finset D) :
    ptrace V (C.proj 0) = (((2 : ℂ) ^ C.r)⁻¹ * (2 : ℂ) ^ Fintype.card {x : D // x ∉ V}) •
      ∑ e ∈ l33_EV C V, l33_H C V e := by
  rw [l33_proj0, l33_ptrace_smul, l33_ptrace_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (l33_EV C V))
    (fun e _ he => l33_ptrace_G_out C V e he)]
  simp only [l33_ptrace_G_in, ← Finset.smul_sum, smul_smul]

lemma l33_sum_shift {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (V : Finset D)
    {M : Type} [AddCommMonoid M] (f : (Fin C.r → ZMod 2) → M) {e : Fin C.r → ZMod 2}
    (he : e ∈ l33_EV C V) :
    ∑ e' ∈ l33_EV C V, f (e + e') = ∑ e' ∈ l33_EV C V, f e' := by
  have hinv : ∀ x : Fin C.r → ZMod 2, e + (e + x) = x := by
    intro x
    funext j
    simp only [Pi.add_apply]
    have : ∀ a b : ZMod 2, a + (a + b) = b := by decide
    exact this _ _
  apply Finset.sum_nbij' (fun x => e + x) (fun x => e + x)
  · intro x hx
    exact l33_EV_add C V he hx
  · intro x hx
    exact l33_EV_add C V he hx
  · intro x _
    exact hinv x
  · intro x _
    exact hinv x
  · intro x _
    rfl

lemma l33_Q_sq {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (V : Finset D) :
    (∑ e ∈ l33_EV C V, l33_H C V e) * (∑ e ∈ l33_EV C V, l33_H C V e) =
      ((l33_EV C V).card : ℂ) • ∑ e ∈ l33_EV C V, l33_H C V e := by
  rw [Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun e he => Finset.sum_congr rfl (fun e' he' => l33_H_mul C hC V he he'))]
  rw [Finset.sum_congr rfl (fun e he => l33_sum_shift C V (fun x => l33_H C V x) he)]
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]

lemma l33_mem_supportedIn {D : Type} (S : Submodule (ZMod 2) (BinVec D)) (U : Set D)
    (v : BinVec D) : v ∈ supportedIn S U ↔ v ∈ S ∧ ∀ q, q ∉ U → ∀ i, v (q, i) = 0 := by
  unfold supportedIn
  rw [Submodule.mem_inf]
  rfl

lemma l33_finrank_space {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hI : C.Indep) :
    Module.finrank (ZMod 2) C.space = C.r := by
  rw [PauliList.space, finrank_span_eq_card hI, Fintype.card_fin]

lemma l33_card_EV {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hI : C.Indep)
    (V : Finset D) :
    (l33_EV C V).card = 2 ^ Module.finrank (ZMod 2) (supportedIn C.space (V : Set D)) := by
  classical
  have hg : ∀ e, l33_g C e ∈ C.space := by
    intro e
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h1 : (l33_EV C V).card = Fintype.card (supportedIn C.space (V : Set D)) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun e => ⟨l33_g C e.1, ?_⟩) ⟨?_, ?_⟩
    · rw [l33_mem_supportedIn]
      refine ⟨hg e.1, fun q hq i => ?_⟩
      have := (Finset.mem_filter.mp e.2).2 q hq
      fin_cases i
      · exact this.1
      · exact this.2
    · intro e e' h
      simp only [Subtype.mk.injEq] at h
      apply Subtype.ext
      have h2 : l33_g C (e.1 + e'.1) = 0 := by
        rw [l33_g_add, h]
        funext p
        have : ∀ a : ZMod 2, a + a = 0 := by decide
        exact this _
      have h3 := l33_g_inj C hI h2
      funext j
      have := congrFun h3 j
      simp only [Pi.add_apply, Pi.zero_apply] at this
      have h4 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact h4 _ _ this
    · intro ⟨v, hv⟩
      rw [l33_mem_supportedIn] at hv
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hv.1
      refine ⟨⟨c, ?_⟩, ?_⟩
      · simp only [l33_EV, Finset.mem_filter, Finset.mem_univ, true_and]
        intro q hq
        have hgc : l33_g C c = v := hc
        rw [hgc]
        exact ⟨hv.2 q hq 0, hv.2 q hq 1⟩
      · apply Subtype.ext
        exact hc
  rw [h1, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

lemma l33_eig_cases {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (μ : ℝ) (hsq : A * A = (μ : ℂ) • A) (i : n) :
    hA.eigenvalues i = 0 ∨ hA.eigenvalues i = μ := by
  set v : n → ℂ := ⇑(hA.eigenvectorBasis i) with hvdef
  set l := hA.eigenvalues i with hl
  have h1 : A *ᵥ v = (l : ℂ) • v := by
    rw [hvdef, hA.mulVec_eigenvectorBasis i]
    ext k
    simp [Complex.real_smul, hl]
  have h2 : A *ᵥ (A *ᵥ v) = (μ : ℂ) • (A *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hsq, Matrix.smul_mulVec]
  rw [h1, Matrix.mulVec_smul, h1, smul_smul, smul_smul] at h2
  have hv : v ≠ 0 := by
    intro h0
    have hn := (hA.eigenvectorBasis).orthonormal.1 i
    have : hA.eigenvectorBasis i = 0 := by
      ext k
      have := congrFun h0 k
      simpa [hvdef] using this
    rw [this, norm_zero] at hn
    exact zero_ne_one hn
  have h3 : ((l : ℂ) * l - μ * l) • v = 0 := by
    rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · have h5 : (l : ℂ) * (l - μ) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp h5 with h6 | h6
    · left; exact_mod_cast h6
    · right
      have : (l : ℂ) = μ := sub_eq_zero.mp h6
      exact_mod_cast this
  · exact absurd h4 hv

lemma l33_r_le {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) : C.r ≤ Fintype.card D := by
  have hH := l33_proj0_herm C hC
  have hsq : C.proj 0 * C.proj 0 = ((1 : ℝ) : ℂ) • C.proj 0 := by
    rw [l33_proj0_sq C hC]
    simp
  have htr := hH.trace_eq_sum_eigenvalues
  rw [l33_trace_proj0 C hI] at htr
  have hcases := l33_eig_cases _ hH 1 hsq
  have hsum : ∑ i, (hH.eigenvalues i : ℂ) =
      (((Finset.univ.filter fun i => hH.eigenvalues i = 1).card : ℕ) : ℂ) := by
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases hcases i with h | h
    · rw [h, if_neg (by norm_num)]
      simp
    · rw [h, if_pos rfl]
      simp
  have htr2 := htr.trans hsum
  set m := (Finset.univ.filter fun i => hH.eigenvalues i = 1).card
  have key : (2 : ℂ) ^ Fintype.card D = (m : ℂ) * 2 ^ C.r := by
    rw [← htr2]
    field_simp
  have key' : 2 ^ Fintype.card D = m * 2 ^ C.r := by exact_mod_cast key
  by_contra hlt
  push Not at hlt
  have : 2 ^ Fintype.card D < 2 ^ C.r := Nat.pow_lt_pow_right (by norm_num) hlt
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [hm, zero_mul] at key'
    exact absurd key' (by positivity)
  · have : 2 ^ C.r ≤ m * 2 ^ C.r := Nat.le_mul_of_pos_left _ hm
    omega

lemma l33_k_add {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) : C.k + C.r = Fintype.card D := by
  unfold PauliList.k
  rw [l33_finrank_space C hI]
  have := l33_r_le C hC hI
  omega

lemma l33_omega_herm {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D)
    (hC : C.Commuting) : C.omega.IsHermitian := by
  unfold PauliList.omega
  have h := l33_proj0_herm C hC
  unfold Matrix.IsHermitian at h ⊢
  rw [Matrix.conjTranspose_smul, h]
  congr 1
  simp [star_inv₀]

lemma l33_two_pow_ne (m : ℕ) : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero

lemma l33_entropy_V {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) (V : Finset D) :
    vnEntropy (ptrace V C.omega) =
      (V.card : ℝ) - Module.finrank (ZMod 2) (supportedIn C.space (V : Set D)) := by
  set a := Module.finrank (ZMod 2) (supportedIn C.space (V : Set D)) with ha
  set c := Fintype.card {x : D // x ∉ V} with hcdef
  have hc : c + V.card = Fintype.card D := by
    rw [hcdef, Fintype.card_subtype_compl, Fintype.card_coe]
    have := Finset.card_le_univ V
    omega
  have hn : (2 : ℂ) ^ C.k * 2 ^ C.r = 2 ^ Fintype.card D := by
    rw [← pow_add, l33_k_add C hC hI]
  have hA : ptrace V C.omega = (((2 : ℂ) ^ C.k)⁻¹ * (((2 : ℂ) ^ C.r)⁻¹ * 2 ^ c)) •
      ∑ e ∈ l33_EV C V, l33_H C V e := by
    rw [PauliList.omega, l33_ptrace_smul, l33_ptrace_proj0, smul_smul]
  have hherm : (ptrace V C.omega).IsHermitian := l33_ptrace_herm V _ (l33_omega_herm C hC)
  have hsq : ptrace V C.omega * ptrace V C.omega =
      (((2 : ℝ) ^ (c + a) / 2 ^ (Fintype.card D) : ℝ) : ℂ) • ptrace V C.omega := by
    rw [hA, Matrix.smul_mul, Matrix.mul_smul, l33_Q_sq C hC V, smul_smul, smul_smul, smul_smul,
      l33_card_EV C hI V]
    congr 1
    push_cast
    rw [← hn]
    field_simp
    ring
  have htr : (ptrace V C.omega).trace = 1 := by
    rw [l33_trace_ptrace, PauliList.omega, Matrix.trace_smul, l33_trace_proj0 C hI, smul_eq_mul,
      ← hn]
    field_simp
  rw [l33_entropy _ hherm _ (by positivity) hsq htr]
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hl2 : Real.log 2 ≠ 0 := by positivity
  field_simp
  rw [← hc]
  push_cast
  ring

lemma l33_entropy_omega {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D)
    (hC : C.Commuting) (hI : C.Indep) : vnEntropy C.omega = (C.k : ℝ) := by
  have hn : (2 : ℂ) ^ C.k * 2 ^ C.r = 2 ^ Fintype.card D := by
    rw [← pow_add, l33_k_add C hC hI]
  have hsq : C.omega * C.omega = ((((2 : ℝ) ^ C.k)⁻¹ : ℝ) : ℂ) • C.omega := by
    rw [PauliList.omega, Matrix.smul_mul, Matrix.mul_smul, l33_proj0_sq C hC, smul_smul,
      smul_smul]
    congr 1
    push_cast
    ring
  have htr : C.omega.trace = 1 := by
    rw [PauliList.omega, Matrix.trace_smul, l33_trace_proj0 C hI, smul_eq_mul, ← hn]
    field_simp
  rw [l33_entropy _ (l33_omega_herm C hC) _ (by positivity) hsq htr]
  rw [Real.log_inv, Real.log_pow]
  have hl2 : Real.log 2 ≠ 0 := by positivity
  field_simp

lemma l33_ab_le {D : Type} [Fintype D] [DecidableEq D] (S : Submodule (ZMod 2) (BinVec D))
    (U : Set D) :
    Module.finrank (ZMod 2) (supportedIn S U) + Module.finrank (ZMod 2) (supportedIn S Uᶜ) ≤
      Module.finrank (ZMod 2) S := by
  have hinf : supportedIn S U ⊓ supportedIn S Uᶜ = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, l33_mem_supportedIn, l33_mem_supportedIn] at hv
    rw [Submodule.mem_bot]
    funext ⟨q, i⟩
    by_cases hq : q ∈ U
    · exact hv.2.2 q (fun h => h hq) i
    · exact hv.1.2 q hq i
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (supportedIn S U) (supportedIn S Uᶜ)
  rw [hinf, finrank_bot, add_zero] at h1
  rw [← h1]
  apply Submodule.finrank_mono
  apply sup_le
  · intro v hv
    exact ((l33_mem_supportedIn S U v).mp hv).1
  · intro v hv
    exact ((l33_mem_supportedIn S Uᶜ v).mp hv).1

lemma l33_part1 {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) (U : Finset D) :
    vnEntropy (ptrace U C.omega) + vnEntropy (ptrace Uᶜ C.omega) - vnEntropy C.omega =
      (chi C.space (U : Set D) : ℝ) := by
  rw [l33_entropy_V C hC hI U, l33_entropy_V C hC hI Uᶜ, l33_entropy_omega C hC hI,
    Finset.coe_compl]
  unfold chi
  have hab := l33_ab_le C.space (U : Set D)
  rw [l33_finrank_space C hI] at hab ⊢
  have hk := l33_k_add C hC hI
  have hcard := Finset.card_compl U
  have hle := Finset.card_le_univ U
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  rw [hcard, Nat.cast_sub hle]
  have hk' : (C.k : ℝ) = Fintype.card D - C.r := by
    rw [← hk]; push_cast; ring
  rw [hk']
  ring

/-! ### Trace duality and the code space -/

lemma l33_sum_split {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) {M : Type}
    [AddCommMonoid M] (F : (D → Fin 2) → M) :
    ∑ x, F x = ∑ a : ↥U → Fin 2, ∑ c : {x : D // x ∉ U} → Fin 2, F (glueCfg U a c) := by
  rw [← (l33_split U).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma l33_te_inner {D : Type} [Fintype D] [DecidableEq D] (U : Finset D)
    (f : (D → Fin 2) → ℂ) (M : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ) (a : ↥U → Fin 2)
    (c : {x : D // x ∉ U} → Fin 2) :
    ∑ y, f y * embedOp U M y (glueCfg U a c) = ∑ a', f (glueCfg U a' c) * M a' a := by
  rw [l33_sum_split U]
  apply Finset.sum_congr rfl
  intro a' _
  rw [Fintype.sum_eq_single c]
  · congr 1
    simp only [embedOp]
    rw [if_pos, l33_restrict_glue, l33_restrict_glue]
    intro w hw
    rw [l33_glue_out U a' c w hw, l33_glue_out U a c w hw]
  · intro c' hc'
    simp only [embedOp]
    rw [if_neg, mul_zero]
    intro h
    apply hc'
    funext ⟨q, hq⟩
    have := h q hq
    rwa [l33_glue_out U a' c' q hq, l33_glue_out U a c q hq] at this

lemma l33_trace_embed {D : Type} [Fintype D] [DecidableEq D] (U : Finset D)
    (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) (M : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ) :
    Matrix.trace (ρ * embedOp U M) = Matrix.trace (ptrace U ρ * M) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [l33_sum_split U]
  apply Finset.sum_congr rfl
  intro a _
  have h1 : ∀ c : {x : D // x ∉ U} → Fin 2,
      ∑ y, ρ (glueCfg U a c) y * embedOp U M y (glueCfg U a c) =
        ∑ a', ρ (glueCfg U a c) (glueCfg U a' c) * M a' a :=
    fun c => l33_te_inner U (ρ (glueCfg U a c)) M a c
  rw [Finset.sum_congr rfl (fun c _ => h1 c)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a' _
  simp only [ptrace]
  rw [Finset.sum_mul]

lemma l33_trace_mul_single {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) (a b : X) :
    Matrix.trace (A * Matrix.single b a (1 : ℂ)) = A a b := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    simp [Ne.symm hi]
  · simp

/-- The binary vector of the expansion of a matrix unit. -/
def l33_wv {X : Type} (b a : X → Fin 2) (z : X → ZMod 2) : BinVec X :=
  fun p => if p.2 = 0 then ((b p.1 : ℕ) : ZMod 2) + ((a p.1 : ℕ) : ZMod 2) else z p.1

lemma l33_single1 (b a i j : Fin 2) :
    ∑ z : ZMod 2, l33_sg (z * ((a : ℕ) : ZMod 2)) *
      l33_xz (((b : ℕ) : ZMod 2) + ((a : ℕ) : ZMod 2)) z i j =
        if i = b ∧ j = a then 2 else 0 := by
  rw [l33_sum_zmod2]
  fin_cases b <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [l33_xz, l33_sg, l33_h11] <;> norm_num

lemma l33_single_expand {X : Type} [Fintype X] [DecidableEq X] (b a : X → Fin 2) :
    Matrix.single b a (1 : ℂ) = ((2 : ℂ) ^ Fintype.card X)⁻¹ •
      ∑ z : X → ZMod 2, l33_sg (∑ q, z q * ((a q : ℕ) : ZMod 2)) • l33_XZ (l33_wv b a z) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, l33_XZ, l33_wv]
  simp only [show (1 : Fin 2) ≠ 0 from by decide, if_true, if_false]
  have h1 : ∀ z : X → ZMod 2, l33_sg (∑ q, z q * ((a q : ℕ) : ZMod 2)) *
      ∏ q, l33_xz (((b q : ℕ) : ZMod 2) + ((a q : ℕ) : ZMod 2)) (z q) (i q) (j q) =
      ∏ q, (l33_sg (z q * ((a q : ℕ) : ZMod 2)) *
        l33_xz (((b q : ℕ) : ZMod 2) + ((a q : ℕ) : ZMod 2)) (z q) (i q) (j q)) := by
    intro z
    rw [Finset.prod_mul_distrib, l33_sg_sum]
  simp only [h1]
  rw [← Fintype.prod_sum (fun (q : X) (zq : ZMod 2) => l33_sg (zq * ((a q : ℕ) : ZMod 2)) *
    l33_xz (((b q : ℕ) : ZMod 2) + ((a q : ℕ) : ZMod 2)) zq (i q) (j q))]
  simp only [l33_single1]
  rw [Matrix.single_apply]
  by_cases h : b = i ∧ a = j
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, if_true, Finset.prod_const, Finset.card_univ]
    field_simp
  · rw [if_neg h]
    have : ∃ q, ¬ (i q = b q ∧ j q = a q) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext fun q => (hc q).1.symm, funext fun q => (hc q).2.symm⟩
    obtain ⟨q, hq⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq), mul_zero]

/-! ### Paulis versus the code space -/

lemma l33_G_zero' {n : Type} [Fintype n] [DecidableEq n] {r : ℕ} (c : Fin r → Matrix n n ℂ) :
    l33_G c 0 = 1 := by
  have h10 : ¬ ((0 : ZMod 2) = 1) := by decide
  simp [l33_G, h10]

lemma l33_G_single {n : Type} [Fintype n] [DecidableEq n] (r : ℕ) (c : Fin r → Matrix n n ℂ)
    (j : Fin r) : l33_G c (Pi.single j 1) = c j := by
  induction r with
  | zero => exact j.elim0
  | succ r ih =>
    rw [l33_G_succ]
    cases j using Fin.cases with
    | zero =>
      simp only [Pi.single_eq_same, if_true]
      have : (fun k : Fin r => (Pi.single (0 : Fin (r + 1)) (1 : ZMod 2) : Fin (r + 1) → ZMod 2)
          k.succ) = 0 := by
        funext k
        simp [Pi.single_apply, Fin.succ_ne_zero]
      rw [this, l33_G_zero', mul_one]
    | succ j =>
      have h1 : (Pi.single j.succ (1 : ZMod 2) : Fin (r + 1) → ZMod 2) 0 = 0 := by
        simp [Pi.single_apply, (Fin.succ_ne_zero j).symm]
      rw [h1, if_neg (by decide), one_mul]
      have : (fun k : Fin r => (Pi.single j.succ (1 : ZMod 2) : Fin (r + 1) → ZMod 2) k.succ) =
          Pi.single j 1 := by
        funext k
        simp [Pi.single_apply, Fin.succ_inj]
      rw [this, ih (fun k => c k.succ) j]

lemma l33_check_proj {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (j : Fin C.r) : C.check j * C.proj 0 = C.proj 0 := by
  rw [l33_proj0, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  rw [← l33_G_single C.r C.check j]
  simp only [l33_G_mul C.r C.check (l33_check_comm C hC) (l33_check_sq C)]
  exact Equiv.sum_comp (Equiv.addLeft (Pi.single j 1)) (fun e => l33_G C.check e)

lemma l33_proj_check {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (j : Fin C.r) : C.proj 0 * C.check j = C.proj 0 := by
  rw [l33_proj0, Matrix.smul_mul, Finset.sum_mul]
  congr 1
  rw [← l33_G_single C.r C.check j]
  simp only [l33_G_mul C.r C.check (l33_check_comm C hC) (l33_check_sq C)]
  exact Equiv.sum_comp (Equiv.addRight (Pi.single j 1)) (fun e => l33_G C.check e)

lemma l33_pauli_comm_proj {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (v : BinVec D)
    (hv : ∀ j, symp v (C.bin j) = 0) : pauliOp v * C.proj 0 = C.proj 0 * pauliOp v := by
  rw [l33_proj0, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have : Commute (pauliOp v) (l33_G C.check e) := by
    apply Commute.list_prod_right
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    split_ifs
    · show pauliOp v * C.check j = C.check j * pauliOp v
      rw [PauliList.check, Matrix.mul_smul, Matrix.smul_mul, l33_pauliOp_comm v (C.bin j) (hv j)]
    · exact Commute.one_right _
  exact this.eq

lemma l33_pauliOp_anti {D : Type} [Fintype D] [DecidableEq D] (v w : BinVec D)
    (h : symp v w = 1) : pauliOp v * pauliOp w = - (pauliOp w * pauliOp v) := by
  rw [l33_pauliOp_eq, l33_pauliOp_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, l33_XZ_mul, l33_XZ_mul, add_comm w v, smul_smul, smul_smul, smul_smul,
    smul_smul, ← neg_smul]
  congr 1
  have h1 := l33_sv_add_symm v w
  rw [h] at h1
  have h2 : l33_sv v w = 1 + l33_sv w v := by
    have : ∀ a b : ZMod 2, a + b = 1 → a = 1 + b := by decide
    exact this _ _ h1
  rw [h2, l33_sg_add, show l33_sg 1 = -1 from if_pos rfl]
  ring

lemma l33_th_ne {D : Type} [Fintype D] (v : BinVec D) : l33_th v ≠ 0 := by
  rw [l33_th, Finset.prod_ne_zero_iff]
  intro q _
  split_ifs
  · exact Complex.I_ne_zero
  · exact one_ne_zero

/-- Extension by zero of a binary vector on `U`. -/
noncomputable def l33_ext {D : Type} [DecidableEq D] (U : Finset D) (u : BinVec ↥U) : BinVec D :=
  fun p => if h : p.1 ∈ U then u (⟨p.1, h⟩, p.2) else 0

lemma l33_res_ext {D : Type} [DecidableEq D] (U : Finset D) (u : BinVec ↥U) :
    l33_res U (l33_ext U u) = u := by
  funext ⟨⟨q, hq⟩, i⟩
  simp [l33_res, l33_ext, hq]

lemma l33_ext_out {D : Type} [DecidableEq D] (U : Finset D) (u : BinVec ↥U) (q : D) (hq : q ∉ U)
    (i : Fin 2) : l33_ext U u (q, i) = 0 := by
  simp [l33_ext, hq]

lemma l33_embed_XZ {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) (u : BinVec ↥U) :
    embedOp U (l33_XZ u) = l33_XZ (l33_ext U u) := by
  rw [l33_XZ_embed U (l33_ext U u) (fun q hq => ⟨l33_ext_out U u q hq 0, l33_ext_out U u q hq 1⟩),
    l33_res_ext]

lemma l33_embed_sum {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) {ι : Type}
    (s : Finset ι) (M : ι → Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ) :
    embedOp U (∑ i ∈ s, M i) = ∑ i ∈ s, embedOp U (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x y
    simp [embedOp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext x y
    simp only [embedOp, Matrix.add_apply]
    split_ifs <;> simp

lemma l33_code_right {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (τ : Matrix (D → Fin 2) (D → Fin 2) ℂ) (hPP : C.proj 0 * τ * C.proj 0 = τ) :
    τ * C.proj 0 = τ := by
  conv_lhs => rw [← hPP]
  rw [mul_assoc, l33_proj0_sq C hC, hPP]

lemma l33_code_left {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (τ : Matrix (D → Fin 2) (D → Fin 2) ℂ) (hPP : C.proj 0 * τ * C.proj 0 = τ) :
    C.proj 0 * τ = τ := by
  conv_lhs => rw [← hPP]
  rw [← mul_assoc, ← mul_assoc, l33_proj0_sq C hC, hPP]

lemma l33_code_pauli_trace {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D)
    (hC : C.Commuting) (U : Finset D) (hd : (U.card : ℕ∞) < C.distance) (v : BinVec D)
    (hvU : ∀ q, q ∉ U → ∀ i, v (q, i) = 0) (ρ σ : Matrix (D → Fin 2) (D → Fin 2) ℂ)
    (hρ : C.IsCodeState ρ) (hσ : C.IsCodeState σ) :
    Matrix.trace (ρ * pauliOp v) = Matrix.trace (σ * pauliOp v) := by
  by_cases hcomm : ∀ j, symp v (C.bin j) = 0
  · have hPcomm := l33_pauli_comm_proj C v hcomm
    have hnotlog : ¬ C.IsLogical v := by
      intro hlog
      have h1 : C.distance ≤ ((bsupp v).card : ℕ∞) := by
        unfold PauliList.distance
        exact iInf₂_le v hlog
      have hsub : bsupp v ⊆ U := by
        intro q hq
        by_contra hqU
        simp [bsupp, hvU q hqU 0, hvU q hqU 1] at hq
      have h2 : ((bsupp v).card : ℕ∞) ≤ (U.card : ℕ∞) := by
        exact_mod_cast Finset.card_le_card hsub
      exact absurd hd (not_lt.mpr (le_trans h1 h2))
    have hfirst : pauliOp v * C.proj 0 = C.proj 0 * pauliOp v * C.proj 0 := by
      rw [← hPcomm, mul_assoc, l33_proj0_sq C hC]
    obtain ⟨c, hc⟩ : ∃ c : ℂ, C.proj 0 * pauliOp v * C.proj 0 = c • C.proj 0 := by
      by_contra hne
      exact hnotlog ⟨hfirst, hne⟩
    have key : ∀ τ, C.IsCodeState τ → Matrix.trace (τ * pauliOp v) = c := by
      intro τ hτ
      obtain ⟨⟨_, htr⟩, hPP⟩ := hτ
      have hτP : τ * C.proj 0 = τ := l33_code_right C hC τ hPP
      calc Matrix.trace (τ * pauliOp v)
          = Matrix.trace (C.proj 0 * (τ * C.proj 0 * pauliOp v)) := by
            conv_lhs => rw [← hPP]
            simp only [mul_assoc]
        _ = Matrix.trace (τ * (C.proj 0 * pauliOp v * C.proj 0)) := by
            rw [Matrix.trace_mul_comm]
            simp only [mul_assoc]
        _ = c * Matrix.trace (τ * C.proj 0) := by
            rw [hc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        _ = c := by rw [hτP, htr, mul_one]
    rw [key ρ hρ, key σ hσ]
  · push Not at hcomm
    obtain ⟨j, hj⟩ := hcomm
    have hj1 : symp v (C.bin j) = 1 := by
      rcases l33_zmod2_cases (symp v (C.bin j)) with h | h
      · exact absurd h hj
      · exact h
    have hanti : pauliOp v * C.check j = - (C.check j * pauliOp v) := by
      rw [PauliList.check, Matrix.mul_smul, Matrix.smul_mul, l33_pauliOp_anti v (C.bin j) hj1,
        smul_neg]
    have key : ∀ τ, C.IsCodeState τ → Matrix.trace (τ * pauliOp v) = 0 := by
      intro τ hτ
      obtain ⟨_, hPP⟩ := hτ
      have hl : C.check j * τ = τ := by
        rw [← l33_code_left C hC τ hPP, ← mul_assoc, l33_check_proj C hC j]
      have hr : τ * C.check j = τ := by
        rw [← l33_code_right C hC τ hPP, mul_assoc, l33_proj_check C hC j]
      have h2 : Matrix.trace (τ * pauliOp v) = - Matrix.trace (τ * pauliOp v) := by
        calc Matrix.trace (τ * pauliOp v) = Matrix.trace (C.check j * (τ * pauliOp v)) := by
              rw [← mul_assoc, hl]
          _ = Matrix.trace (τ * (pauliOp v * C.check j)) := by
              rw [Matrix.trace_mul_comm, mul_assoc]
          _ = - Matrix.trace (τ * C.check j * pauliOp v) := by
              rw [hanti, Matrix.mul_neg, Matrix.trace_neg, mul_assoc]
          _ = - Matrix.trace (τ * pauliOp v) := by rw [hr]
      have h3 : (2 : ℂ) * Matrix.trace (τ * pauliOp v) = 0 := by linear_combination h2
      simpa using h3
    rw [key ρ hρ, key σ hσ]

lemma l33_part3 {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (U : Finset D) (hd : (U.card : ℕ∞) < C.distance) : C.Correctable U := by
  intro ρ σ hρ hσ
  ext a b
  rw [← l33_trace_mul_single (ptrace U ρ) a b, ← l33_trace_mul_single (ptrace U σ) a b,
    ← l33_trace_embed, ← l33_trace_embed, l33_single_expand, l33_embed_smul, l33_embed_sum]
  simp only [l33_embed_smul, l33_embed_XZ, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul,
    Matrix.trace_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  set v := l33_ext U (l33_wv b a z)
  have hv : l33_XZ v = (l33_th v)⁻¹ • pauliOp v := by
    rw [l33_pauliOp_eq, smul_smul, inv_mul_cancel₀ (l33_th_ne v), one_smul]
  rw [hv, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  congr 1
  exact l33_code_pauli_trace C hC U hd v (fun q hq i => l33_ext_out U _ q hq i) ρ σ hρ hσ

/-! ### Correctability excludes logical operators on `U` -/

lemma l33_g_mem {D : Type} [Fintype D] (C : PauliList D) (e : Fin C.r → ZMod 2) :
    l33_g C e ∈ C.space :=
  Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

lemma l33_trace_proj_pauli_out {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D)
    (v : BinVec D) (hvS : v ∉ C.space) : Matrix.trace (C.proj 0 * pauliOp v) = 0 := by
  rw [l33_proj0, Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum,
    Finset.sum_eq_zero, smul_zero]
  intro e _
  have hP : l33_IsXZ (pauliOp v) v := ⟨l33_th v, l33_pauliOp_eq v⟩
  apply l33_IsXZ_trace (l33_IsXZ_mul (l33_G_IsXZ C e) hP)
  intro h
  apply hvS
  have : v = l33_g C e := by
    funext p
    have h1 := congrFun h p
    simp only [Pi.add_apply, Pi.zero_apply] at h1
    have h2 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
    exact h2 _ _ h1
  rw [this]
  exact l33_g_mem C e

lemma l33_trace_proj {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) : Matrix.trace (C.proj 0) = (2 : ℂ) ^ C.k := by
  rw [l33_trace_proj0 C hI, ← l33_k_add C hC hI, pow_add]
  field_simp

lemma l33_no_logical {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) (U : Finset D) (hcor : C.Correctable U) (v : BinVec D)
    (hvU : ∀ q, q ∉ U → ∀ i, v (q, i) = 0) (hv : ∀ j, symp v (C.bin j) = 0) : v ∈ C.space := by
  by_contra hvS
  set P := pauliOp v with hPdef
  set Pz := C.proj 0 with hPzdef
  have hPc : P * Pz = Pz * P := l33_pauli_comm_proj C v hv
  have hPsq : P * P = 1 := l33_pauliOp_sq v
  have hPh : Pᴴ = P := l33_pauliOp_herm v
  have hPzsq : Pz * Pz = Pz := l33_proj0_sq C hC
  have hPzh : Pzᴴ = Pz := l33_proj0_herm C hC
  have htr0 : Matrix.trace (Pz * P) = 0 := l33_trace_proj_pauli_out C v hvS
  have htrP : Matrix.trace Pz = (2 : ℂ) ^ C.k := l33_trace_proj C hC hI
  set A := Pz * P with hAdef
  have hAA : A * A = Pz := by
    rw [hAdef, mul_assoc, ← mul_assoc P, hPc, mul_assoc, hPsq, mul_one]
    first
      | exact hPzsq
      | rw [← mul_assoc, hPzsq]
  have hPzA : Pz * A = A := by rw [hAdef, ← mul_assoc, hPzsq]
  have hAPz : A * Pz = A := by rw [hAdef, mul_assoc, hPc, ← mul_assoc, hPzsq]
  have hAh : Aᴴ = A := by rw [hAdef, Matrix.conjTranspose_mul, hPh, hPzh, hPc]
  have hAP : A * P = Pz := by rw [hAdef, mul_assoc, hPsq, mul_one]
  have hk : (2 : ℂ) ^ C.k ≠ 0 := pow_ne_zero _ two_ne_zero
  let ρt : ℝ → Matrix (D → Fin 2) (D → Fin 2) ℂ := fun t => ((2 : ℂ) ^ C.k)⁻¹ • (Pz + (t : ℂ) • A)
  have hcode : ∀ t : ℝ, t * t = 1 → C.IsCodeState (ρt t) := by
    intro t ht
    have htc : (t : ℂ) * t = 1 := by exact_mod_cast ht
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · set M := Pz + (t : ℂ) • A with hM
      have hMh : Mᴴ = M := by
        rw [hM, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPzh, hAh]
        simp
      have hMM : Mᴴ * M = (2 : ℂ) • (Pz + (t : ℂ) • A) := by
        rw [hMh, hM, add_mul, mul_add, mul_add, hPzsq, Matrix.mul_smul, hPzA, Matrix.smul_mul,
          hAPz, Matrix.smul_mul, Matrix.mul_smul, hAA, smul_smul, htc, one_smul, two_smul]
        abel
      have hρ : ρt t = (((2 : ℂ) ^ C.k)⁻¹ * (1 / 2)) • (Mᴴ * M) := by
        rw [hMM, smul_smul]
        show ((2 : ℂ) ^ C.k)⁻¹ • (Pz + (t : ℂ) • A) = _
        congr 1
        ring
      rw [hρ]
      have hc : (0 : ℂ) ≤ ((2 : ℂ) ^ C.k)⁻¹ * (1 / 2) := by
        have : ((2 : ℂ) ^ C.k)⁻¹ * (1 / 2) = (((2 : ℝ) ^ C.k)⁻¹ * (1 / 2) : ℝ) := by push_cast; ring
        rw [this]
        exact Complex.zero_le_real.mpr (by positivity)
      exact (Matrix.posSemidef_conjTranspose_mul_self M).smul hc
    · show Matrix.trace (((2 : ℂ) ^ C.k)⁻¹ • (Pz + (t : ℂ) • A)) = 1
      rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, htrP, hAdef, htr0, smul_zero,
        add_zero, smul_eq_mul, inv_mul_cancel₀ hk]
    · show Pz * (((2 : ℂ) ^ C.k)⁻¹ • (Pz + (t : ℂ) • A)) * Pz = ((2 : ℂ) ^ C.k)⁻¹ • (Pz + (t : ℂ) • A)
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hPzsq, hPzsq, Matrix.mul_smul,
        Matrix.smul_mul, hPzA, hAPz]
  have htrace : ∀ t : ℝ, Matrix.trace (ρt t * P) = t := by
    intro t
    show Matrix.trace ((((2 : ℂ) ^ C.k)⁻¹ • (Pz + (t : ℂ) • A)) * P) = t
    rw [Matrix.smul_mul, add_mul, Matrix.smul_mul, hAP, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_smul, htrP, ← hAdef, htr0, zero_add, smul_eq_mul, smul_eq_mul]
    field_simp
  set PU := (l33_th v) • l33_XZ (l33_res U v) with hPU
  have hPemb : P = embedOp U PU := by
    rw [hPU, l33_embed_smul, ← l33_XZ_embed U v (fun q hq => ⟨hvU q hq 0, hvU q hq 1⟩),
      hPdef, l33_pauliOp_eq]
  have k1 : Matrix.trace (ptrace U (ρt 1) * PU) = 1 := by
    rw [← l33_trace_embed, ← hPemb, htrace 1]
    simp
  have k2 : Matrix.trace (ptrace U (ρt (-1)) * PU) = -1 := by
    rw [← l33_trace_embed, ← hPemb, htrace (-1)]
    simp
  have heq := hcor (ρt 1) (ρt (-1)) (hcode 1 (by norm_num)) (hcode (-1) (by norm_num))
  rw [heq, k2] at k1
  norm_num at k1

/-! ### Symplectic linear algebra -/

lemma l33_symp_add_left {X : Type} [Fintype X] (v v' w : BinVec X) :
    symp (v + v') w = symp v w + symp v' w := by
  simp only [symp, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma l33_symp_smul_left {X : Type} [Fintype X] (c : ZMod 2) (v w : BinVec X) :
    symp (c • v) w = c • symp v w := by
  simp only [symp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma l33_symp_comm {X : Type} [Fintype X] (v w : BinVec X) : symp v w = symp w v := by
  simp only [symp]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The symplectic form as a bilinear form. -/
noncomputable def l33_B (X : Type) [Fintype X] : LinearMap.BilinForm (ZMod 2) (BinVec X) :=
  LinearMap.mk₂ (ZMod 2) (fun v w => symp v w) l33_symp_add_left l33_symp_smul_left
    (fun v w w' => by
      rw [l33_symp_comm, l33_symp_add_left, l33_symp_comm w, l33_symp_comm w'])
    (fun c v w => by rw [l33_symp_comm, l33_symp_smul_left, l33_symp_comm])

lemma l33_B_apply {X : Type} [Fintype X] (v w : BinVec X) : l33_B X v w = symp v w := rfl

lemma l33_symp_single {X : Type} [Fintype X] [DecidableEq X] (v : BinVec X) (q : X) (i : Fin 2) :
    symp v (Pi.single (q, i) 1) = v (q, i + 1) := by
  simp only [symp, Pi.single_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single q]
  · fin_cases i <;> simp <;> decide
  · intro q' _ hq'
    simp [hq']
  · simp

lemma l33_B_ker (X : Type) [Fintype X] [DecidableEq X] : LinearMap.ker (l33_B X) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  rw [Submodule.mem_bot]
  funext ⟨q, i⟩
  have h := LinearMap.congr_fun hv (Pi.single (q, i + 1) 1)
  rw [LinearMap.zero_apply, l33_B_apply, l33_symp_single] at h
  have : i + 1 + 1 = i := by fin_cases i <;> decide
  rw [this] at h
  exact h

lemma l33_finrank_bin (X : Type) [Fintype X] :
    Module.finrank (ZMod 2) (BinVec X) = 2 * Fintype.card X := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- Restriction to `U` as a linear map. -/
noncomputable def l33_resL {D : Type} (U : Finset D) : BinVec D →ₗ[ZMod 2] BinVec ↥U where
  toFun := l33_res U
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extension by zero as a linear map. -/
noncomputable def l33_extL {D : Type} [DecidableEq D] (U : Finset D) :
    BinVec ↥U →ₗ[ZMod 2] BinVec D where
  toFun := l33_ext U
  map_add' u u' := by
    funext p
    simp only [l33_ext, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c u := by
    funext p
    simp only [l33_ext, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

lemma l33_ext_res {D : Type} [DecidableEq D] (U : Finset D) (v : BinVec D)
    (hv : ∀ q, q ∉ U → ∀ i, v (q, i) = 0) : l33_ext U (l33_res U v) = v := by
  funext ⟨q, i⟩
  by_cases hq : q ∈ U
  · simp [l33_ext, l33_res, hq]
  · simp [l33_ext, hq, hv q hq i]

lemma l33_symp_ext {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) (u : BinVec ↥U)
    (w : BinVec D) : symp (l33_ext U u) w = symp u (l33_res U w) := by
  simp only [symp]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun q => q ∈ U)]
  have h2 : ∑ q : {q // q ∉ U}, (l33_ext U u (q.1, 0) * w (q.1, 1) +
      l33_ext U u (q.1, 1) * w (q.1, 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    simp [l33_ext_out U u q.1 q.2]
  rw [h2, add_zero]
  have h1 : ∀ q : {q // q ∈ U}, l33_ext U u (q.1, 0) * w (q.1, 1) +
      l33_ext U u (q.1, 1) * w (q.1, 0) = u (q, 0) * l33_res U w (q, 1) +
        u (q, 1) * l33_res U w (q, 0) := by
    intro q
    simp [l33_ext, l33_res, q.2]
  simp only [h1]
  convert rfl

lemma l33_iso {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    {v w : BinVec D} (hv : v ∈ C.space) (hw : w ∈ C.space) : symp v w = 0 := by
  have h1 : ∀ j, ∀ v ∈ C.space, symp v (C.bin j) = 0 := by
    intro j
    have : C.space ≤ LinearMap.ker ((l33_B D).flip (C.bin j)) := by
      rw [PauliList.space, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hC i j
    intro v hv
    exact this hv
  have : C.space ≤ LinearMap.ker (l33_B D v) := by
    rw [PauliList.space, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    show l33_B D v (C.bin j) = 0
    rw [l33_B_apply]
    exact h1 j v hv
  exact this hw

lemma l33_dim_identity {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D)
    (hC : C.Commuting) (hI : C.Indep) (U : Finset D) (hcor : C.Correctable U) :
    Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) + C.r =
      2 * U.card + Module.finrank (ZMod 2) (supportedIn C.space ((U : Set D)ᶜ)) := by
  set W := Submodule.map (l33_resL U) C.space with hW
  set O := (l33_B ↥U).orthogonal W with hO
  have h5 : Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) O = 2 * U.card := by
    have := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := l33_B ↥U) W
    rw [l33_B_ker, inf_bot_eq, finrank_bot, add_zero, l33_finrank_bin, Fintype.card_coe] at this
    exact this
  have h6 : Module.finrank (ZMod 2) W +
      Module.finrank (ZMod 2) (supportedIn C.space ((U : Set D)ᶜ)) = C.r := by
    set f := (l33_resL U).domRestrict C.space with hf
    have hr := LinearMap.finrank_range_add_finrank_ker f
    rw [hf, LinearMap.range_domRestrict, l33_finrank_space C hI, ← hf] at hr
    have hk : Submodule.map C.space.subtype (LinearMap.ker f) =
        supportedIn C.space ((U : Set D)ᶜ) := by
      ext v
      rw [l33_mem_supportedIn, Submodule.mem_map]
      constructor
      · rintro ⟨s, hs, rfl⟩
        rw [LinearMap.mem_ker] at hs
        refine ⟨s.2, fun q hq i => ?_⟩
        have hqU : q ∈ U := by simpa using hq
        have := congrFun hs (⟨q, hqU⟩, i)
        exact this
      · rintro ⟨hvS, hvU⟩
        refine ⟨⟨v, hvS⟩, ?_, rfl⟩
        rw [LinearMap.mem_ker]
        funext ⟨⟨q, hq⟩, i⟩
        exact hvU q (by simpa using hq) i
    rw [← Submodule.finrank_map_subtype_eq C.space (LinearMap.ker f), hk] at hr
    exact hr
  have hmem : ∀ v, v ∈ Submodule.map (l33_extL U) O ↔ v ∈ supportedIn C.space (U : Set D) := by
    intro v
    rw [Submodule.mem_map, l33_mem_supportedIn]
    constructor
    · rintro ⟨m, hm, rfl⟩
      have hsupp : ∀ q, q ∉ U → ∀ i, l33_ext U m (q, i) = 0 :=
        fun q hq i => l33_ext_out U m q hq i
      refine ⟨?_, fun q hq i => hsupp q hq i⟩
      apply l33_no_logical C hC hI U hcor _ hsupp
      intro j
      show symp (l33_ext U m) (C.bin j) = 0
      rw [l33_symp_ext, l33_symp_comm]
      exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hm) (l33_res U (C.bin j))
        ⟨C.bin j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
    · rintro ⟨hvS, hvU⟩
      refine ⟨l33_res U v, ?_, l33_ext_res U v hvU⟩
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro n hn
      obtain ⟨s, hs, rfl⟩ := hn
      show symp (l33_res U s) (l33_res U v) = 0
      rw [l33_symp_comm, ← l33_symp_ext, l33_ext_res U v hvU]
      exact l33_iso C hC hvS hs
  have h8 : Module.finrank (ZMod 2) O =
      Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) := by
    have hinj : Function.Injective (l33_extL U) := by
      intro u u' h
      have := congrArg (l33_res U) h
      simpa [l33_extL, l33_res_ext] using this
    have hmap : Submodule.map (l33_extL U) O = supportedIn C.space (U : Set D) := by
      ext v
      exact hmem v
    rw [(Submodule.equivMapOfInjective (l33_extL U) hinj O).finrank_eq, hmap]
  omega

/-! ### Code states used in part (4) -/

lemma l33_trace_omega {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D)
    (hC : C.Commuting) (hI : C.Indep) : C.omega.trace = 1 := by
  rw [PauliList.omega, Matrix.trace_smul, l33_trace_proj C hC hI, smul_eq_mul,
    inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]

lemma l33_omega_code {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D)
    (hC : C.Commuting) (hI : C.Indep) : C.IsCodeState C.omega := by
  refine ⟨⟨?_, l33_trace_omega C hC hI⟩, ?_⟩
  · have hP : C.proj 0 = (C.proj 0)ᴴ * C.proj 0 := by
      rw [l33_proj0_herm C hC, l33_proj0_sq C hC]
    rw [PauliList.omega, hP]
    have hc : (0 : ℂ) ≤ ((2 : ℂ) ^ C.k)⁻¹ := by
      have : ((2 : ℂ) ^ C.k)⁻¹ = (((2 : ℝ) ^ C.k)⁻¹ : ℝ) := by push_cast; ring
      rw [this]
      exact Complex.zero_le_real.mpr (by positivity)
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul hc
  · rw [PauliList.omega, Matrix.mul_smul, Matrix.smul_mul, l33_proj0_sq C hC, l33_proj0_sq C hC]

lemma l33_pure_code {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D)
    (hC : C.Commuting) (ψ : (D → Fin 2) → ℂ) (hn : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (hψ : C.proj 0 *ᵥ ψ = ψ) : C.IsCodeState (Matrix.vecMulVec ψ (star ψ)) := by
  refine ⟨⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩, ?_⟩
  · rw [Matrix.trace_vecMulVec]
    simp only [dotProduct, Pi.star_apply]
    have h : ∀ x, ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [h]
    rw [← Complex.ofReal_sum, hn, Complex.ofReal_one]
  · rw [Matrix.mul_vecMulVec, hψ, Matrix.vecMulVec_mul]
    congr 1
    have := Matrix.star_mulVec (C.proj 0) ψ
    rw [hψ, l33_proj0_herm C hC] at this
    exact this.symm

/-! ### The theorem -/

theorem l33_main {D : Type} [Fintype D] [DecidableEq D]
    (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) :
    vnEntropy (ptrace U C.omega) + vnEntropy (ptrace Uᶜ C.omega) - vnEntropy C.omega =
        (chi C.space (U : Set D) : ℝ) ∧
    (C.Correctable U →
        (chi C.space (U : Set D) : ℝ) = 2 * vnEntropy (ptrace U C.omega) ∧
        (chi C.space (U : Set D) : ℤ) =
          2 * ((U.card : ℤ) - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)))) ∧
    (((U.card : ℕ∞) < C.distance) → C.Correctable U) ∧
    (C.Correctable U → ∀ ψ : (D → Fin 2) → ℂ, ∑ x, ‖ψ x‖ ^ 2 = 1 → C.proj 0 *ᵥ ψ = ψ →
        ptrace U (Matrix.vecMulVec ψ (star ψ)) = ptrace U C.omega ∧
        vnEntropy (ptrace U (Matrix.vecMulVec ψ (star ψ))) =
          (chi C.space (U : Set D) : ℝ) / 2) := by
  have hchiZ : C.Correctable U → (chi C.space (U : Set D) : ℤ) =
      2 * ((U.card : ℤ) - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D))) := by
    intro hcor
    have hdim := l33_dim_identity C hC hI U hcor
    have hab := l33_ab_le C.space (U : Set D)
    rw [l33_finrank_space C hI] at hab
    unfold chi
    rw [l33_finrank_space C hI]
    omega
  have hchiR : C.Correctable U →
      (chi C.space (U : Set D) : ℝ) = 2 * vnEntropy (ptrace U C.omega) := by
    intro hcor
    rw [l33_entropy_V C hC hI U]
    have h := hchiZ hcor
    have h' : ((chi C.space (U : Set D) : ℤ) : ℝ) = ((2 * ((U.card : ℤ) -
        Module.finrank (ZMod 2) (supportedIn C.space (U : Set D))) : ℤ) : ℝ) := by
      rw [h]
    push_cast at h'
    rw [h']
  refine ⟨l33_part1 C hC hI U, fun hcor => ⟨hchiR hcor, hchiZ hcor⟩, l33_part3 C hC U, ?_⟩
  intro hcor ψ hn hψ
  have heq : ptrace U (Matrix.vecMulVec ψ (star ψ)) = ptrace U C.omega :=
    hcor _ _ (l33_pure_code C hC ψ hn hψ) (l33_omega_code C hC hI)
  refine ⟨heq, ?_⟩
  rw [heq, hchiR hcor]
  ring


/-! ## Lemma 3.4: tensor products across the cut -/

/-- Configuration restricted to the complement of `U`. -/
def l34_rV {D : Type} (U : Finset D) (x : D → Fin 2) : {q : D // q ∉ U} → Fin 2 := fun q => x q

/-- `A ⊗ B` across the cut `U | Uᶜ`. -/
def l34_tens {D : Type} (U : Finset D) (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  fun x y => A (restrictCfg U x) (restrictCfg U y) * B (l34_rV U x) (l34_rV U y)

lemma l34_rV_glue {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) (a : ↥U → Fin 2)
    (c : {x : D // x ∉ U} → Fin 2) : l34_rV U (glueCfg U a c) = c := by
  funext ⟨q, hq⟩
  exact l33_glue_out U a c q hq

lemma l34_tens_mul {D : Type} [Fintype D] [DecidableEq D] (U : Finset D)
    (A A' : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B B' : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    l34_tens U A B * l34_tens U A' B' = l34_tens U (A * A') (B * B') := by
  ext x z
  rw [Matrix.mul_apply, l33_sum_split U]
  simp only [l34_tens, l33_restrict_glue, l34_rV_glue, Matrix.mul_apply]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  ring

lemma l34_tens_conjT {D : Type} (U : Finset D) (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    (l34_tens U A B)ᴴ = l34_tens U Aᴴ Bᴴ := by
  ext x y
  simp [l34_tens, Matrix.conjTranspose_apply, mul_comm]

lemma l34_ptrace_tens {D : Type} [Fintype D] [DecidableEq D] (U : Finset D)
    (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    ptrace U (l34_tens U A B) = (Matrix.trace B) • A := by
  ext a b
  simp only [ptrace, l34_tens, l33_restrict_glue, l34_rV_glue, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, ← Finset.mul_sum]
  ring

/-- Partial trace over `U`, keeping the complement. -/
noncomputable def l34_ptraceV {D : Type} [Fintype D] [DecidableEq D] (U : Finset D)
    (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ :=
  fun c c' => ∑ a : ↥U → Fin 2, M (glueCfg U a c) (glueCfg U a c')

lemma l34_ptraceV_tens {D : Type} [Fintype D] [DecidableEq D] (U : Finset D)
    (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    l34_ptraceV U (l34_tens U A B) = (Matrix.trace A) • B := by
  ext c c'
  simp only [l34_ptraceV, l34_tens, l33_restrict_glue, l34_rV_glue, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag, Finset.sum_mul]

/-- The reshaped outer product `vec(A) vec(B)ᵀ`. -/
def l34_O {D : Type} {U : Finset D} (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    Matrix ((↥U → Fin 2) × (↥U → Fin 2))
      (({x : D // x ∉ U} → Fin 2) × ({x : D // x ∉ U} → Fin 2)) ℂ :=
  fun p q => A p.1 p.2 * B q.1 q.2

lemma l34_cut_tens {D : Type} [Fintype D] [DecidableEq D] (U : Finset D)
    (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    cutMatrix U (vecOp (l34_tens U A B)) = l34_O A B := by
  ext p q
  simp [cutMatrix, vecOp, l34_tens, l34_O, l33_restrict_glue, l34_rV_glue]

/-- Hilbert–Schmidt inner product. -/
def l34_HS {X : Type} [Fintype X] (A B : Matrix X X ℂ) : ℂ := ∑ i, ∑ j, star (A i j) * B i j

lemma l34_HS_trace {X : Type} [Fintype X] (A B : Matrix X X ℂ) :
    l34_HS A B = Matrix.trace (Aᴴ * B) := by
  simp only [l34_HS, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

lemma l34_O_triple {D : Type} [Fintype D] [DecidableEq D] {U : Finset D}
    (A A' A'' : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B B' B'' : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    l34_O A B * (l34_O A' B')ᴴ * l34_O A'' B'' = (l34_HS B' B * l34_HS A' A'') • l34_O A B'' := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, l34_O, Matrix.smul_apply, smul_eq_mul]
  have hB : ∑ n : ({x : D // x ∉ U} → Fin 2) × ({x : D // x ∉ U} → Fin 2),
      B n.1 n.2 * star (B' n.1 n.2) = l34_HS B' B := by
    simp only [l34_HS, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hA : ∑ m : (↥U → Fin 2) × (↥U → Fin 2), star (A' m.1 m.2) * A'' m.1 m.2 = l34_HS A' A'' := by
    simp only [l34_HS, Fintype.sum_prod_type]
  have hin : ∀ m : (↥U → Fin 2) × (↥U → Fin 2),
      ∑ n : ({x : D // x ∉ U} → Fin 2) × ({x : D // x ∉ U} → Fin 2),
        A p.1 p.2 * B n.1 n.2 * star (A' m.1 m.2 * B' n.1 n.2) =
      A p.1 p.2 * star (A' m.1 m.2) * l34_HS B' B := by
    intro m
    rw [← hB, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _
    rw [star_mul']
    ring
  simp only [hin]
  rw [← hA, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro m _
  ring

/-- Restriction of a binary vector to the complement of `U`. -/
def l34_resV {D : Type} (U : Finset D) (v : BinVec D) : BinVec {q : D // q ∉ U} :=
  fun p => v (p.1.1, p.2)

lemma l34_XZ_tens {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) (g : BinVec D) :
    l33_XZ g = l34_tens U (l33_XZ (l33_res U g)) (l33_XZ (l34_resV U g)) := by
  ext x y
  simp only [l33_XZ, l34_tens, l33_res, l34_resV, restrictCfg, l34_rV]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun q => q ∈ U)]
  congr 1
  convert rfl

lemma l33_th_star {D : Type} [Fintype D] (v : BinVec D) : l33_th v * star (l33_th v) = 1 := by
  rw [l33_th, star_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro q _
  split_ifs
  · simp [Complex.ext_iff]
  · simp

lemma l33_XZ_unitary {D : Type} [Fintype D] [DecidableEq D] (u : BinVec D) :
    l33_XZ u * (l33_XZ u)ᴴ = 1 := by
  have h1 : pauliOp u * (pauliOp u)ᴴ = 1 := by rw [l33_pauliOp_herm, l33_pauliOp_sq]
  have h2 : star (l33_th u) * l33_th u = 1 := by rw [mul_comm]; exact l33_th_star u
  rw [l33_pauliOp_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h1
  first
    | rw [h2, one_smul] at h1; exact h1
    | rw [l33_th_star, one_smul] at h1; exact h1

lemma l33_XZ_zero' {D : Type} [Fintype D] [DecidableEq D] : l33_XZ (0 : BinVec D) = 1 :=
  l33_XZ_zero

/-- The phase of `G(e)`. -/
noncomputable def l34_c {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D)
    (e : Fin C.r → ZMod 2) : ℂ := Classical.choose (l33_G_IsXZ C e)

lemma l34_c_spec {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (e : Fin C.r → ZMod 2) :
    l33_G C.check e = l34_c C e • l33_XZ (l33_g C e) := Classical.choose_spec (l33_G_IsXZ C e)

/-- The `U`-factor of `G(e)`. -/
def l34_A {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (U : Finset D)
    (e : Fin C.r → ZMod 2) : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ := l33_XZ (l33_res U (l33_g C e))

/-- The `Uᶜ`-factor of `G(e)`. -/
noncomputable def l34_B {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (U : Finset D)
    (e : Fin C.r → ZMod 2) : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ :=
  l34_c C e • l33_XZ (l34_resV U (l33_g C e))

lemma l34_tens_smul_right {D : Type} (U : Finset D) (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) (c : ℂ) :
    l34_tens U A (c • B) = c • l34_tens U A B := by
  ext x y
  simp only [l34_tens, Matrix.smul_apply, smul_eq_mul]
  ring

lemma l34_tens_smul_left {D : Type} (U : Finset D) (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) (c : ℂ) :
    l34_tens U (c • A) B = c • l34_tens U A B := by
  ext x y
  simp only [l34_tens, Matrix.smul_apply, smul_eq_mul]
  ring

lemma l34_G_tens {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (U : Finset D)
    (e : Fin C.r → ZMod 2) : l33_G C.check e = l34_tens U (l34_A C U e) (l34_B C U e) := by
  rw [l34_c_spec, l34_XZ_tens U, l34_B, l34_tens_smul_right]
  rfl

lemma l34_c_star {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (e : Fin C.r → ZMod 2) : l34_c C e * star (l34_c C e) = 1 := by
  have h1 : l33_G C.check e * (l33_G C.check e)ᴴ = 1 := by
    rw [l33_G_herm C.r C.check (l33_check_comm C hC) (l33_check_herm C),
      l33_G_mul C.r C.check (l33_check_comm C hC) (l33_check_sq C)]
    have : e + e = 0 := by
      funext j
      have : ∀ a : ZMod 2, a + a = 0 := by decide
      exact this _
    rw [this, l33_G_zero']
  rw [l34_c_spec, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    l33_XZ_unitary] at h1
  have h2 := congrFun (congrFun h1 (fun _ => 0)) (fun _ => 0)
  simpa using h2

lemma l34_A_unitary {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (U : Finset D)
    (e : Fin C.r → ZMod 2) : l34_A C U e * (l34_A C U e)ᴴ = 1 := l33_XZ_unitary _

lemma l34_B_unitary {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (U : Finset D) (e : Fin C.r → ZMod 2) : l34_B C U e * (l34_B C U e)ᴴ = 1 := by
  rw [l34_B, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    l33_XZ_unitary, l34_c_star C hC e, one_smul]

lemma l34_resV_zero {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (U : Finset D)
    (h : Fin C.r → ZMod 2) (hh : h ∈ l33_EV C U) : l34_resV U (l33_g C h) = 0 := by
  have := (Finset.mem_filter.mp hh).2
  funext ⟨⟨q, hq⟩, i⟩
  fin_cases i
  · exact (this q hq).1
  · exact (this q hq).2

lemma l34_res_zero {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (U : Finset D)
    (h : Fin C.r → ZMod 2) (hh : h ∈ l33_EV C Uᶜ) : l33_res U (l33_g C h) = 0 := by
  have := (Finset.mem_filter.mp hh).2
  funext ⟨⟨q, hq⟩, i⟩
  have hq' : q ∉ Uᶜ := by simpa using hq
  fin_cases i
  · exact (this q hq').1
  · exact (this q hq').2

lemma l34_trace_B {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (U : Finset D)
    (h : Fin C.r → ZMod 2) :
    Matrix.trace (l34_B C U h) = if h ∈ l33_EV C U then
      l34_c C h * (2 : ℂ) ^ Fintype.card {q : D // q ∉ U} else 0 := by
  rw [l34_B, Matrix.trace_smul, l33_XZ_trace, smul_eq_mul]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    apply h2
    simp only [l33_EV, Finset.mem_filter, Finset.mem_univ, true_and]
    intro q hq
    exact ⟨congrFun h1 (⟨q, hq⟩, 0), congrFun h1 (⟨q, hq⟩, 1)⟩
  · exact absurd (l34_resV_zero C U h h2) h1
  · simp

lemma l34_trace_A {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (U : Finset D)
    (h : Fin C.r → ZMod 2) :
    Matrix.trace (l34_A C U h) = if h ∈ l33_EV C Uᶜ then (2 : ℂ) ^ U.card else 0 := by
  rw [l34_A, l33_XZ_trace]
  split_ifs with h1 h2 h2
  · rw [Fintype.card_coe]
  · exfalso
    apply h2
    simp only [l33_EV, Finset.mem_filter, Finset.mem_univ, true_and]
    intro q hq
    have hqU : q ∈ U := by simpa using hq
    exact ⟨congrFun h1 (⟨q, hqU⟩, 0), congrFun h1 (⟨q, hqU⟩, 1)⟩
  · exact absurd (l34_res_zero C U h h2) h1
  · rfl

lemma l34_K1 {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (U : Finset D) (f e : Fin C.r → ZMod 2) :
    l34_HS (l34_B C U f) (l34_B C U e) • l34_A C U e =
      Matrix.trace (l34_B C U (f + e)) • (l34_A C U f * l34_A C U (f + e)) := by
  have hG : (l33_G C.check f)ᴴ * l33_G C.check e = l33_G C.check (f + e) := by
    rw [l33_G_herm C.r C.check (l33_check_comm C hC) (l33_check_herm C),
      l33_G_mul C.r C.check (l33_check_comm C hC) (l33_check_sq C)]
  rw [l34_G_tens C U f, l34_G_tens C U e, l34_G_tens C U (f + e), l34_tens_conjT,
    l34_tens_mul] at hG
  have hp := congrArg (ptrace U) hG
  rw [l34_ptrace_tens, l34_ptrace_tens] at hp
  have h2 := congrArg (fun X => l34_A C U f * X) hp
  simp only [Matrix.mul_smul, ← mul_assoc, l34_A_unitary, one_mul] at h2
  rw [l34_HS_trace]
  exact h2

lemma l34_K2 {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (U : Finset D) (f g : Fin C.r → ZMod 2) :
    l34_HS (l34_A C U f) (l34_A C U g) • l34_B C U g =
      Matrix.trace (l34_A C U (f + g)) • (l34_B C U f * l34_B C U (f + g)) := by
  have hG : (l33_G C.check f)ᴴ * l33_G C.check g = l33_G C.check (f + g) := by
    rw [l33_G_herm C.r C.check (l33_check_comm C hC) (l33_check_herm C),
      l33_G_mul C.r C.check (l33_check_comm C hC) (l33_check_sq C)]
  rw [l34_G_tens C U f, l34_G_tens C U g, l34_G_tens C U (f + g), l34_tens_conjT,
    l34_tens_mul] at hG
  have hp := congrArg (l34_ptraceV U) hG
  rw [l34_ptraceV_tens, l34_ptraceV_tens] at hp
  have h2 := congrArg (fun X => l34_B C U f * X) hp
  simp only [Matrix.mul_smul, ← mul_assoc, l34_B_unitary C hC, one_mul] at h2
  rw [l34_HS_trace]
  exact h2

lemma l34_S1 {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (U : Finset D)
    (h : Fin C.r → ZMod 2) :
    Matrix.trace (l34_B C U h) • l34_tens U (l34_A C U h) 1 =
      ((2 : ℂ) ^ Fintype.card {q : D // q ∉ U}) •
        (if h ∈ l33_EV C U then l33_G C.check h else 0) := by
  rw [l34_trace_B]
  split_ifs with hh
  · rw [l34_G_tens C U h, l34_B, l34_resV_zero C U h hh, l33_XZ_zero, l34_tens_smul_right,
      smul_smul, mul_comm]
  · rw [zero_smul, smul_zero]

lemma l34_S2 {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (U : Finset D)
    (h : Fin C.r → ZMod 2) :
    Matrix.trace (l34_A C U h) • l34_tens U 1 (l34_B C U h) =
      ((2 : ℂ) ^ U.card) • (if h ∈ l33_EV C Uᶜ then l33_G C.check h else 0) := by
  rw [l34_trace_A]
  split_ifs with hh
  · rw [l34_G_tens C U h, l34_A, l34_res_zero C U h hh, l33_XZ_zero]
  · rw [zero_smul, smul_zero]

lemma l34_O_sum_left {D : Type} [Fintype D] [DecidableEq D] {U : Finset D} {ι : Type}
    (s : Finset ι) (X : ι → Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    l34_O (∑ i ∈ s, X i) B = ∑ i ∈ s, l34_O (X i) B := by
  ext p q
  simp [l34_O, Matrix.sum_apply, Finset.sum_mul]

lemma l34_O_sum_right {D : Type} [Fintype D] [DecidableEq D] {U : Finset D} {ι : Type}
    (s : Finset ι) (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (Y : ι → Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    l34_O A (∑ i ∈ s, Y i) = ∑ i ∈ s, l34_O A (Y i) := by
  ext p q
  simp [l34_O, Matrix.sum_apply, Finset.mul_sum]

lemma l34_O_smul {D : Type} {U : Finset D} (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) (x y : ℂ) :
    l34_O (x • A) (y • B) = (x * y) • l34_O A B := by
  ext p q
  simp only [l34_O, Matrix.smul_apply, smul_eq_mul]
  ring

lemma l34_tens_sum_left {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) {ι : Type}
    (s : Finset ι) (X : ι → Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    l34_tens U (∑ i ∈ s, X i) B = ∑ i ∈ s, l34_tens U (X i) B := by
  ext x y
  simp [l34_tens, Matrix.sum_apply, Finset.sum_mul]

lemma l34_tens_sum_right {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) {ι : Type}
    (s : Finset ι) (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (Y : ι → Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    l34_tens U A (∑ i ∈ s, Y i) = ∑ i ∈ s, l34_tens U A (Y i) := by
  ext x y
  simp [l34_tens, Matrix.sum_apply, Finset.mul_sum]

lemma l34_cut_sum {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) {ι : Type}
    (s : Finset ι) (X : ι → Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    cutMatrix U (vecOp (∑ i ∈ s, X i)) = ∑ i ∈ s, cutMatrix U (vecOp (X i)) := by
  ext p q
  simp [cutMatrix, vecOp, Matrix.sum_apply]

lemma l34_cut_smul {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) (c : ℂ)
    (X : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    cutMatrix U (vecOp (c • X)) = c • cutMatrix U (vecOp X) := by
  ext p q
  simp [cutMatrix, vecOp]

lemma l34_Gc {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (U : Finset D)
    (e : Fin C.r → ZMod 2) :
    cutMatrix U (vecOp (l33_G C.check e)) = l34_O (l34_A C U e) (l34_B C U e) := by
  rw [l34_G_tens C U e, l34_cut_tens]

lemma l34_sum_ite {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (E : Finset (Fin C.r → ZMod 2)) :
    ∑ h, (if h ∈ E then l33_G C.check h else 0) = ∑ h ∈ E, l33_G C.check h := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma l34_QU {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (U : Finset D) :
    l34_tens U (∑ h, Matrix.trace (l34_B C U h) • l34_A C U h) 1 =
      ((2 : ℂ) ^ Fintype.card {q : D // q ∉ U}) • ∑ h ∈ l33_EV C U, l33_G C.check h := by
  rw [l34_tens_sum_left]
  simp only [l34_tens_smul_left, l34_S1]
  rw [← Finset.smul_sum, l34_sum_ite]

lemma l34_QV {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (U : Finset D) :
    l34_tens U 1 (∑ h, Matrix.trace (l34_A C U h) • l34_B C U h) =
      ((2 : ℂ) ^ U.card) • ∑ h ∈ l33_EV C Uᶜ, l33_G C.check h := by
  rw [l34_tens_sum_right]
  simp only [l34_tens_smul_right, l34_S2]
  rw [← Finset.smul_sum, l34_sum_ite]

lemma l34_per_f {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (U : Finset D) (f : Fin C.r → ZMod 2) :
    ∑ e, ∑ g, cutMatrix U (vecOp (l33_G C.check e)) * (cutMatrix U (vecOp (l33_G C.check f)))ᴴ *
        cutMatrix U (vecOp (l33_G C.check g)) =
      ((2 : ℂ) ^ Fintype.card {q : D // q ∉ U} * (2 : ℂ) ^ U.card) •
        cutMatrix U (vecOp (l33_G C.check f * (∑ h ∈ l33_EV C U, l33_G C.check h) *
          (∑ h ∈ l33_EV C Uᶜ, l33_G C.check h))) := by
  simp only [l34_Gc, l34_O_triple]
  have h1 : ∀ e g, (l34_HS (l34_B C U f) (l34_B C U e) * l34_HS (l34_A C U f) (l34_A C U g)) •
      l34_O (l34_A C U e) (l34_B C U g) =
      l34_O (Matrix.trace (l34_B C U (f + e)) • (l34_A C U f * l34_A C U (f + e)))
        (Matrix.trace (l34_A C U (f + g)) • (l34_B C U f * l34_B C U (f + g))) := by
    intro e g
    rw [← l34_K1 C hC U f e, ← l34_K2 C hC U f g, l34_O_smul]
  simp only [h1]
  rw [Finset.sum_congr rfl (fun e _ => (l34_O_sum_right _ _ _).symm), ← l34_O_sum_left]
  have hA : ∑ e, Matrix.trace (l34_B C U (f + e)) • (l34_A C U f * l34_A C U (f + e)) =
      l34_A C U f * ∑ h, Matrix.trace (l34_B C U h) • l34_A C U h := by
    rw [Matrix.mul_sum]
    simp only [Matrix.mul_smul]
    exact Equiv.sum_comp (Equiv.addLeft f)
      (fun h => Matrix.trace (l34_B C U h) • (l34_A C U f * l34_A C U h))
  have hB : ∑ g, Matrix.trace (l34_A C U (f + g)) • (l34_B C U f * l34_B C U (f + g)) =
      l34_B C U f * ∑ h, Matrix.trace (l34_A C U h) • l34_B C U h := by
    rw [Matrix.mul_sum]
    simp only [Matrix.mul_smul]
    exact Equiv.sum_comp (Equiv.addLeft f)
      (fun h => Matrix.trace (l34_A C U h) • (l34_B C U f * l34_B C U h))
  rw [hA, hB, ← l34_cut_smul]
  congr 2
  rw [show ((2 : ℂ) ^ Fintype.card {q : D // q ∉ U} * (2 : ℂ) ^ U.card) •
      (l33_G C.check f * (∑ h ∈ l33_EV C U, l33_G C.check h) *
        (∑ h ∈ l33_EV C Uᶜ, l33_G C.check h)) =
      l33_G C.check f * (((2 : ℂ) ^ Fintype.card {q : D // q ∉ U}) •
        ∑ h ∈ l33_EV C U, l33_G C.check h) *
        (((2 : ℂ) ^ U.card) • ∑ h ∈ l33_EV C Uᶜ, l33_G C.check h) by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]]
  rw [← l34_QU, ← l34_QV, l34_G_tens C U f, l34_tens_mul, l34_tens_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]
  rw [l34_cut_tens]

lemma l34_sumG_mul {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (E : Finset (Fin C.r → ZMod 2)) :
    (∑ f, l33_G C.check f) * ∑ h ∈ E, l33_G C.check h = (E.card : ℂ) • ∑ f, l33_G C.check f := by
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  simp only [l33_G_mul C.r C.check (l33_check_comm C hC) (l33_check_sq C)]
  have : ∀ h : Fin C.r → ZMod 2, ∑ f, l33_G C.check (f + h) = ∑ f, l33_G C.check f :=
    fun h => Equiv.sum_comp (Equiv.addRight h) (fun f => l33_G C.check f)
  simp only [this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]

lemma l34_star_two_pow_inv (m : ℕ) : star (((2 : ℂ) ^ m)⁻¹) = ((2 : ℂ) ^ m)⁻¹ := by
  rw [star_inv₀, star_pow]
  congr 2
  simp [Complex.ext_iff]

lemma l34_triple {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting)
    (U : Finset D) :
    cutMatrix U (vecOp (C.proj 0)) * (cutMatrix U (vecOp (C.proj 0)))ᴴ *
        cutMatrix U (vecOp (C.proj 0)) =
      (((2 : ℂ) ^ C.r)⁻¹ * ((2 : ℂ) ^ C.r)⁻¹ *
        ((2 : ℂ) ^ Fintype.card {q : D // q ∉ U} * (2 : ℂ) ^ U.card) *
        (((l33_EV C U).card : ℂ) * ((l33_EV C Uᶜ).card : ℂ))) •
        cutMatrix U (vecOp (C.proj 0)) := by
  set S := ∑ e, cutMatrix U (vecOp (l33_G C.check e)) with hSdef
  have hX : cutMatrix U (vecOp (C.proj 0)) = ((2 : ℂ) ^ C.r)⁻¹ • S := by
    rw [l33_proj0, l34_cut_smul, l34_cut_sum]
  have hS : S * Sᴴ * S = ((2 : ℂ) ^ Fintype.card {q : D // q ∉ U} * (2 : ℂ) ^ U.card) •
      ((((l33_EV C U).card : ℂ) * ((l33_EV C Uᶜ).card : ℂ)) • S) := by
    have h1 : S * Sᴴ * S = ∑ f, ∑ e, ∑ g, cutMatrix U (vecOp (l33_G C.check e)) *
        (cutMatrix U (vecOp (l33_G C.check f)))ᴴ * cutMatrix U (vecOp (l33_G C.check g)) := by
      rw [hSdef]
      simp only [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl (fun e _ => Finset.sum_comm)).trans ?_
      rw [Finset.sum_comm]
    rw [h1]
    simp only [l34_per_f C hC U]
    rw [← Finset.smul_sum, ← l34_cut_sum, ← Finset.sum_mul, ← Finset.sum_mul,
      l34_sumG_mul C hC, Matrix.smul_mul, l34_sumG_mul C hC, smul_smul, l34_cut_smul, l34_cut_sum]
  rw [hX, Matrix.conjTranspose_smul, l34_star_two_pow_inv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hS]
  simp only [smul_smul]
  congr 1
  ring

lemma l34_trace_cut {D : Type} [Fintype D] [DecidableEq D] (U : Finset D)
    (X : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    Matrix.trace (cutMatrix U (vecOp X) * (cutMatrix U (vecOp X))ᴴ) = Matrix.trace (X * Xᴴ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, cutMatrix,
    vecOp, Fintype.sum_prod_type]
  rw [l33_sum_split U]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  rw [l33_sum_split U]

/-- The same checks with the signs shifted by a syndrome. -/
def l34_shift {D : Type} [Fintype D] (C : PauliList D) (s : Fin C.r → ZMod 2) : PauliList D :=
  ⟨C.r, C.bin, C.sign + s⟩

lemma l34_proj_shift {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D)
    (s : Fin C.r → ZMod 2) : C.proj s = (l34_shift C s).proj 0 := by
  simp only [PauliList.proj, PauliList.check, l34_shift]
  congr 1
  apply List.ofFn_inj.mpr
  funext j
  have h10 : ¬ ((0 : ZMod 2) = 1) := by decide
  show (1 / 2 : ℂ) • (1 + (if s j = 1 then (-1 : ℂ) else 1) •
      (if C.sign j = 1 then (-1 : ℂ) else 1) • pauliOp (C.bin j)) =
    (1 / 2 : ℂ) • (1 + (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) •
      (if C.sign j + s j = 1 then (-1 : ℂ) else 1) • pauliOp (C.bin j))
  rw [if_neg h10, one_smul, smul_smul]
  congr 3
  rcases l33_zmod2_cases (C.sign j) with h | h <;> rcases l33_zmod2_cases (s j) with h' | h' <;>
    simp [h, h', l33_h11]

theorem l34_main {D : Type} [Fintype D] [DecidableEq D]
    (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) :
    let v : ((D → Fin 2) × (D → Fin 2)) → ℂ := fun p =>
      ((Real.sqrt (C.proj 0).trace.re : ℝ) : ℂ)⁻¹ * vecOp (C.proj 0) p
    let M := cutMatrix U v
    let R := M * Mᴴ
    R * R = ((2 : ℂ) ^ chi C.space (U : Set D))⁻¹ • R ∧
      R.rank = 2 ^ chi C.space (U : Set D) ∧
      vnEntropy R = (chi C.space (U : Set D) : ℝ) := by
  intro v M R
  set X := cutMatrix U (vecOp (C.proj 0)) with hXdef
  have htrP := l33_trace_proj C hC hI
  have hre : (C.proj 0).trace.re = (2 : ℝ) ^ C.k := by
    rw [htrP, show (2 : ℂ) ^ C.k = (((2 : ℝ) ^ C.k : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  set σ : ℂ := ((Real.sqrt (C.proj 0).trace.re : ℝ) : ℂ)⁻¹ with hσ
  have hM : M = σ • X := by
    ext p q
    simp [M, v, X, cutMatrix, vecOp, Matrix.smul_apply, hσ]
  have hσσ : σ * star σ = (((2 : ℝ) ^ C.k)⁻¹ : ℝ) := by
    rw [hσ, hre, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have hR : R = (σ * star σ) • (X * Xᴴ) := by
    simp only [R, hM, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  set a := Module.finrank (ZMod 2) (supportedIn C.space (U : Set D))
  set b := Module.finrank (ZMod 2) (supportedIn C.space ((U : Set D)ᶜ))
  set χ := chi C.space (U : Set D) with hχdef
  have hab := l33_ab_le C.space (U : Set D)
  rw [l33_finrank_space C hI] at hab
  have hχ : χ + a + b = C.r := by
    rw [hχdef]; unfold chi; rw [l33_finrank_space C hI]; omega
  have hEU : ((l33_EV C U).card : ℂ) = 2 ^ a := by rw [l33_card_EV C hI U]; push_cast; rfl
  have hEV : ((l33_EV C Uᶜ).card : ℂ) = 2 ^ b := by
    rw [l33_card_EV C hI Uᶜ, Finset.coe_compl]; push_cast; rfl
  have hc : Fintype.card {q : D // q ∉ U} + U.card = Fintype.card D := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have := Finset.card_le_univ U
    omega
  have hk := l33_k_add C hC hI
  have hμ : (((2 : ℝ) ^ C.k)⁻¹ : ℝ) * (((2 : ℂ) ^ C.r)⁻¹ * ((2 : ℂ) ^ C.r)⁻¹ *
      ((2 : ℂ) ^ Fintype.card {q : D // q ∉ U} * (2 : ℂ) ^ U.card) *
      (((l33_EV C U).card : ℂ) * ((l33_EV C Uᶜ).card : ℂ))) = ((2 : ℂ) ^ χ)⁻¹ := by
    rw [hEU, hEV, ← pow_add, hc]
    push_cast
    rw [← hk, ← hχ]
    field_simp
    ring
  have hsq : R * R = ((2 : ℂ) ^ χ)⁻¹ • R := by
    rw [hR, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h3 : X * Xᴴ * (X * Xᴴ) = (X * Xᴴ * X) * Xᴴ := by simp only [Matrix.mul_assoc]
    rw [h3, l34_triple C hC U, Matrix.smul_mul, smul_smul, smul_smul, ← hμ, hσσ]
    congr 1
    ring
  have htr : R.trace = 1 := by
    rw [hR, Matrix.trace_smul, l34_trace_cut, l33_proj0_herm C hC, l33_proj0_sq C hC, htrP,
      hσσ, smul_eq_mul]
    push_cast
    field_simp
  have hH : R.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  have hμpos : (0 : ℝ) < ((2 : ℝ) ^ χ)⁻¹ := by positivity
  have hsq' : R * R = ((((2 : ℝ) ^ χ)⁻¹ : ℝ) : ℂ) • R := by rw [hsq]; push_cast; rfl
  refine ⟨hsq, ?_, ?_⟩
  · rw [hH.rank_eq_card_non_zero_eigs]
    have hcases := l33_eig_cases R hH _ hsq'
    have hsum : ∑ i, hH.eigenvalues i = 1 := by
      have h := hH.trace_eq_sum_eigenvalues
      rw [htr] at h
      have h' : ((∑ i, hH.eigenvalues i : ℝ) : ℂ) = 1 := by rw [h]; push_cast; rfl
      exact_mod_cast h'
    have hsum2 : ∑ i, hH.eigenvalues i =
        (Fintype.card {i // hH.eigenvalues i ≠ 0} : ℝ) * ((2 : ℝ) ^ χ)⁻¹ := by
      rw [Fintype.card_subtype, Finset.cast_card, Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      rcases hcases i with h | h
      · simp [h]
      · rw [h, if_pos (ne_of_gt hμpos), one_mul]
    rw [hsum] at hsum2
    have : (Fintype.card {i // hH.eigenvalues i ≠ 0} : ℝ) = (2 : ℝ) ^ χ := by
      field_simp at hsum2
      linarith
    exact_mod_cast this
  · rw [l33_entropy R hH _ hμpos hsq' htr, Real.log_inv, Real.log_pow]
    have hl2 : Real.log 2 ≠ 0 := by positivity
    field_simp

theorem solution {D : Type} [Fintype D] [DecidableEq D]
    (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (s : Fin C.r → ZMod 2)
    (U : Finset D) :
    let v : ((D → Fin 2) × (D → Fin 2)) → ℂ := fun p =>
      ((Real.sqrt (C.proj s).trace.re : ℝ) : ℂ)⁻¹ * vecOp (C.proj s) p
    let M := cutMatrix U v
    let R := M * Mᴴ
    R * R = ((2 : ℂ) ^ chi C.space (U : Set D))⁻¹ • R ∧
      R.rank = 2 ^ chi C.space (U : Set D) ∧
      vnEntropy R = (chi C.space (U : Set D) : ℝ) := by
  rw [l34_proj_shift C s]
  exact l34_main (l34_shift C s) hC hI U
