-- Prove2me | solution 1 for DecCosetMoE.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:30:13.256295+00:00
-- url     : https://prove2.me/submissions/d4d03cf4-a183-4cda-bda2-41e02f9f5c69

import Mathlib
import Definitions.hex_75.hex_a9.Def_DecCosetMoE_UE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open DecCosetMoE

namespace A4L4

open QiOPoQ.Supplement

/-- Squared Euclidean norm. -/
noncomputable def nsq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

lemma nsq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) : 0 ≤ nsq x :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

lemma nsq_smul {ι : Type*} [Fintype ι] (c : ℂ) (x : ι → ℂ) :
    nsq (c • x) = Complex.normSq c * nsq x := by
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]

lemma opNorm_bdd {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) :
    BddAbove (Set.range fun v : {v : κ → ℂ // ∑ i, Complex.normSq (v i) = 1} =>
      Real.sqrt (∑ i, Complex.normSq ((M.mulVec v.1) i))) := by
  refine ⟨Real.sqrt (∑ i, (∑ j, ‖M i j‖) ^ 2), ?_⟩
  rintro _ ⟨v, rfl⟩
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have hv : ∀ j, ‖v.1 j‖ ≤ 1 := by
    intro j
    have h1 : Complex.normSq (v.1 j) ≤ 1 :=
      calc Complex.normSq (v.1 j) ≤ ∑ j, Complex.normSq (v.1 j) :=
            Finset.single_le_sum (f := fun j => Complex.normSq (v.1 j))
              (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
        _ = 1 := v.2
    rw [Complex.normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg (v.1 j)]
  have h2 : ‖(M.mulVec v.1) i‖ ≤ ∑ j, ‖M i j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j _ => ?_))
    rw [norm_mul]
    have := hv j
    have := norm_nonneg (M i j)
    nlinarith
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

lemma le_opNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) (v : κ → ℂ)
    (hv : nsq v = 1) : Real.sqrt (nsq (M *ᵥ v)) ≤ opNorm M :=
  le_ciSup (opNorm_bdd M) ⟨v, hv⟩

lemma opNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) : 0 ≤ opNorm M :=
  Real.iSup_nonneg (fun _ => Real.sqrt_nonneg _)

lemma opNorm_le_of {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v : κ → ℂ, nsq v = 1 → Real.sqrt (nsq (M *ᵥ v)) ≤ c) : opNorm M ≤ c := by
  unfold opNorm
  by_cases hne : Nonempty {v : κ → ℂ // ∑ i, Complex.normSq (v i) = 1}
  · exact ciSup_le (fun v => h v.1 v.2)
  · rw [not_nonempty_iff] at hne
    rw [Real.iSup_of_isEmpty]
    exact hc

lemma norm_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) (x : κ → ℂ) :
    Real.sqrt (nsq (M *ᵥ x)) ≤ opNorm M * Real.sqrt (nsq x) := by
  by_cases hx : nsq x = 0
  · have hx0 : x = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (x i))).mp hx i
        (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp this
    subst hx0
    simp [nsq]
  · have hpos : 0 < nsq x := lt_of_le_of_ne (nsq_nonneg x) (Ne.symm hx)
    set t := Real.sqrt (nsq x) with ht
    have htpos : 0 < t := Real.sqrt_pos.mpr hpos
    have hunit : nsq (((t⁻¹ : ℝ) : ℂ) • x) = 1 := by
      rw [nsq_smul, Complex.normSq_ofReal]
      have : t * t = nsq x := Real.mul_self_sqrt (nsq_nonneg x)
      field_simp
      linarith
    have h1 := le_opNorm M _ hunit
    rw [Matrix.mulVec_smul, nsq_smul, Complex.normSq_ofReal, Real.sqrt_mul (by positivity),
      Real.sqrt_mul_self (by positivity)] at h1
    have := mul_le_mul_of_nonneg_left h1 htpos.le
    rw [← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul] at this
    linarith

/-- The Hermitian inner product. -/
noncomputable def cip {ι : Type*} [Fintype ι] (x y : ι → ℂ) : ℂ := ∑ i, star (x i) * y i

lemma cip_self {ι : Type*} [Fintype ι] (x : ι → ℂ) : cip x x = (nsq x : ℂ) := by
  unfold cip nsq
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

lemma cip_mulVec {ι : Type*} [Fintype ι] (x : ι → ℂ) (M : Matrix ι ι ℂ) (y : ι → ℂ) :
    cip x (M *ᵥ y) = cip (Mᴴ *ᵥ x) y := by
  unfold cip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul,
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma cip_smul_left {ι : Type*} [Fintype ι] (c : ℂ) (x y : ι → ℂ) :
    cip (c • x) y = star c * cip x y := by
  unfold cip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma cip_smul_right {ι : Type*} [Fintype ι] (c : ℂ) (x y : ι → ℂ) :
    cip x (c • y) = c * cip x y := by
  unfold cip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma cip_sub_right {ι : Type*} [Fintype ι] (x y z : ι → ℂ) :
    cip x (y - z) = cip x y - cip x z := by
  unfold cip
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.sub_apply]
  ring

lemma cip_swap {ι : Type*} [Fintype ι] (x y : ι → ℂ) : cip y x = star (cip x y) := by
  unfold cip
  rw [star_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [star_mul', star_star, mul_comm]

lemma norm_cip_le {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    ‖cip x y‖ ≤ Real.sqrt (nsq x) * Real.sqrt (nsq y) := by
  unfold cip
  have h1 : ‖∑ i, star (x i) * y i‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_)))
    rw [norm_mul, norm_star]
  have h2 : ∑ i, ‖x i‖ * ‖y i‖ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have e1 : nsq x = ∑ i, ‖x i‖ ^ 2 := by
    unfold nsq; exact Finset.sum_congr rfl (fun i _ => Complex.normSq_eq_norm_sq _)
  have e2 : nsq y = ∑ i, ‖y i‖ ^ 2 := by
    unfold nsq; exact Finset.sum_congr rfl (fun i _ => Complex.normSq_eq_norm_sq _)
  rw [e1, e2]
  exact le_trans h1 h2

section Spec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unitary of eigenvectors. -/
noncomputable def Umat {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Matrix ι ι ℂ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℂ)

lemma U_mul_star {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Umat hA * (Umat hA)ᴴ = 1 := by
  have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rw [Unitary.coe_star, Matrix.star_eq_conjTranspose] at this
  exact this

lemma star_mul_U {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (Umat hA)ᴴ * Umat hA = 1 := by
  have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [Matrix.star_eq_conjTranspose] at this
  exact this

lemma spec_A {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = Umat hA * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (Umat hA)ᴴ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

open Classical in
lemma spec_proj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ℝ → Prop) :
    specProj A p = Umat hA *
      Matrix.diagonal (fun i => if p (hA.eigenvalues i) then (1 : ℂ) else 0) * (Umat hA)ᴴ := by
  unfold specProj
  rw [dif_pos hA]
  ext x y
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  simp only [Umat, Matrix.IsHermitian.eigenvectorUnitary_apply]
  split_ifs
  · simp [ketbra]
  · simp

lemma quad_diag (U : Matrix ι ι ℂ) (d : ι → ℂ) (x : ι → ℂ) :
    cip x ((U * Matrix.diagonal d * Uᴴ) *ᵥ x) =
      ∑ i, d i * (Complex.normSq ((Uᴴ *ᵥ x) i) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cip_mulVec]
  unfold cip
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mulVec_diagonal, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

lemma nsq_unitary (U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1) (x : ι → ℂ) : nsq (Uᴴ *ᵥ x) = nsq x := by
  have h : cip (Uᴴ *ᵥ x) (Uᴴ *ᵥ x) = cip x x := by
    rw [← cip_mulVec x U (Uᴴ *ᵥ x), Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [cip_self, cip_self] at h
  exact_mod_cast h

lemma diag_herm (U : Matrix ι ι ℂ) (d : ι → ℝ) :
    (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ)ᴴ =
      U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ := by
  have hD : (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)))ᴴ =
      Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD]
  simp only [Matrix.mul_assoc]

lemma diag_mul_diag (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (d e : ι → ℂ) :
    (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal e * Uᴴ) =
      U * Matrix.diagonal (fun i => d i * e i) * Uᴴ := by
  have : (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal e * Uᴴ) =
      U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal e * Uᴴ := by
    simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

lemma quad_diag_re (U : Matrix ι ι ℂ) (d : ι → ℝ) (x : ι → ℂ) :
    (cip x ((U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) *ᵥ x)).re =
      ∑ i, d i * Complex.normSq ((Uᴴ *ᵥ x) i) := by
  rw [quad_diag, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

open Classical in
lemma proj_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ℝ → Prop) :
    specProj A p = Umat hA *
      Matrix.diagonal (fun i => (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ)) * (Umat hA)ᴴ := by
  rw [spec_proj hA p]
  have : (fun i => if p (hA.eigenvalues i) then (1 : ℂ) else 0) =
      (fun i => (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ)) := by
    funext i
    split_ifs <;> simp
  rw [this]

lemma proj_herm {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ℝ → Prop) :
    (specProj A p)ᴴ = specProj A p := by
  rw [proj_eq hA p]
  exact diag_herm _ _

lemma proj_idem {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ℝ → Prop) :
    specProj A p * specProj A p = specProj A p := by
  classical
  rw [proj_eq hA p, diag_mul_diag _ (star_mul_U hA)]
  have : (fun i => (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ) *
      (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ)) =
      (fun i => (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ)) := by
    funext i
    split_ifs <;> simp
  rw [this]

lemma proj_comm {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ℝ → Prop) :
    A * specProj A p = specProj A p * A := by
  classical
  have h := star_mul_U hA
  calc A * specProj A p =
      (Umat hA * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (Umat hA)ᴴ) *
        (Umat hA * Matrix.diagonal (fun i =>
          (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ)) * (Umat hA)ᴴ) := by
        rw [← spec_A hA, ← proj_eq hA p]
    _ = (Umat hA * Matrix.diagonal (fun i =>
          (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ)) * (Umat hA)ᴴ) *
        (Umat hA * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (Umat hA)ᴴ) := by
        rw [diag_mul_diag _ h, diag_mul_diag _ h]
        rw [show (fun i => ((hA.eigenvalues i : ℝ) : ℂ) *
            (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ)) =
            (fun i => (((if p (hA.eigenvalues i) then 1 else 0 : ℝ)) : ℂ) *
              ((hA.eigenvalues i : ℝ) : ℂ)) from funext (fun i => mul_comm _ _)]
    _ = specProj A p * A := by rw [← spec_A hA, ← proj_eq hA p]

lemma proj_fix {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ℝ → Prop) (u : ι → ℂ)
    (hu : specProj A p *ᵥ u = u) (i : ι) (hi : ¬ p (hA.eigenvalues i)) :
    ((Umat hA)ᴴ *ᵥ u) i = 0 := by
  classical
  have h1 : (Umat hA)ᴴ *ᵥ (specProj A p *ᵥ u) = (Umat hA)ᴴ *ᵥ u := by rw [hu]
  rw [proj_eq hA p, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, star_mul_U hA,
    Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
  have h2 := congrFun h1 i
  rw [Matrix.mulVec_diagonal, if_neg hi] at h2
  simp at h2
  exact h2.symm

lemma proj_quad_ge {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (κ : ℝ) (u : ι → ℂ)
    (hu : specProj A (fun x => κ ≤ x) *ᵥ u = u) : κ * nsq u ≤ (cip u (A *ᵥ u)).re := by
  conv_rhs => rw [spec_A hA]
  rw [quad_diag_re, ← nsq_unitary (Umat hA) (U_mul_star hA) u]
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  by_cases hi : κ ≤ hA.eigenvalues i
  · exact mul_le_mul_of_nonneg_right hi (Complex.normSq_nonneg _)
  · rw [proj_fix hA _ u hu i hi]
    simp

lemma proj_quad_le {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (l : ℝ) (w : ι → ℂ)
    (hw : specProj A (fun x => x ≤ l) *ᵥ w = w) : (cip w (A *ᵥ w)).re ≤ l * nsq w := by
  conv_lhs => rw [spec_A hA]
  rw [quad_diag_re, ← nsq_unitary (Umat hA) (U_mul_star hA) w]
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  by_cases hi : hA.eigenvalues i ≤ l
  · exact mul_le_mul_of_nonneg_right hi (Complex.normSq_nonneg _)
  · rw [proj_fix hA _ w hw i hi]
    simp

end Spec

section Core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma core_bound (A B P Q : Matrix ι ι ℂ) (κ l : ℝ) (hκl : l < κ)
    (hQh : Qᴴ = Q) (hQQ : Q * Q = Q) (hAQ : A * Q = Q * A)
    (hPh : Pᴴ = P) (hPP : P * P = P) (hBP : B * P = P * B) (hBh : Bᴴ = B)
    (hQA : ∀ u, Q *ᵥ u = u → κ * nsq u ≤ (cip u (A *ᵥ u)).re)
    (hPB : ∀ w, P *ᵥ w = w → (cip w (B *ᵥ w)).re ≤ l * nsq w) :
    opNorm (P * Q) ≤ opNorm (A - B) / (κ - l) := by
  have hκl' : 0 < κ - l := by linarith
  have hRHS : 0 ≤ opNorm (A - B) / (κ - l) := div_nonneg (opNorm_nonneg _) hκl'.le
  by_cases hι : IsEmpty ι
  · apply opNorm_le_of _ _ hRHS
    intro v hv
    exfalso
    unfold nsq at hv
    simp at hv
  rw [not_isEmpty_iff] at hι
  obtain ⟨X, hXdef⟩ : ∃ X, X = P * Q := ⟨_, rfl⟩
  rw [← hXdef]
  have hN : (Xᴴ * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  obtain ⟨i0, hi0⟩ := Finite.exists_max hN.eigenvalues
  obtain ⟨ν, hνdef⟩ : ∃ ν, ν = hN.eigenvalues i0 := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : ι → ℂ, u = ⇑(hN.eigenvectorBasis i0) := ⟨_, rfl⟩
  have hNu : (Xᴴ * X) *ᵥ u = (ν : ℂ) • u := by
    rw [hudef, hN.mulVec_eigenvectorBasis, hνdef]
    ext k
    simp [Complex.real_smul]
  have hu1 : nsq u = 1 := by
    have h := congrFun (congrFun (star_mul_U hN) i0) i0
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h2 : ((nsq u : ℝ) : ℂ) = 1 := by
      rw [← h]
      unfold nsq
      push_cast
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
      simp only [Umat, Matrix.IsHermitian.eigenvectorUnitary_apply, hudef]
      rfl
    exact_mod_cast h2
  have hquad : ∀ x, (cip x ((Xᴴ * X) *ᵥ x)).re ≤ ν * nsq x := by
    intro x
    have hNe := spec_A hN
    calc (cip x ((Xᴴ * X) *ᵥ x)).re =
        (cip x ((Umat hN * Matrix.diagonal (fun i => ((hN.eigenvalues i : ℝ) : ℂ)) *
          (Umat hN)ᴴ) *ᵥ x)).re := by rw [← hNe]
      _ = ∑ i, hN.eigenvalues i * Complex.normSq (((Umat hN)ᴴ *ᵥ x) i) := quad_diag_re _ _ _
      _ ≤ ∑ i, ν * Complex.normSq (((Umat hN)ᴴ *ᵥ x) i) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hνdef ▸ hi0 i)
            (Complex.normSq_nonneg _))
      _ = ν * nsq x := by
          rw [← Finset.mul_sum, ← nsq_unitary (Umat hN) (U_mul_star hN) x]
          rfl
  have hXv : ∀ v, nsq (X *ᵥ v) = (cip v ((Xᴴ * X) *ᵥ v)).re := by
    intro v
    rw [← Matrix.mulVec_mulVec, cip_mulVec, Matrix.conjTranspose_conjTranspose, cip_self,
      Complex.ofReal_re]
  have hXu : nsq (X *ᵥ u) = ν := by
    rw [hXv, hNu, cip_smul_right, cip_self, hu1]
    simp
  have hν0 : 0 ≤ ν := hXu ▸ nsq_nonneg _
  -- the operator norm of `X` is at most `√ν`
  have step1 : opNorm X ≤ Real.sqrt ν := by
    apply opNorm_le_of _ _ (Real.sqrt_nonneg _)
    intro v hv
    apply Real.sqrt_le_sqrt
    rw [hXv]
    have := hquad v
    rw [hv, mul_one] at this
    exact this
  refine le_trans step1 ?_
  by_cases hν : ν = 0
  · rw [hν, Real.sqrt_zero]; exact hRHS
  have hνpos : 0 < ν := lt_of_le_of_ne hν0 (Ne.symm hν)
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt ν := ⟨_, rfl⟩
  rw [← hsdef]
  have hs : 0 < s := hsdef ▸ Real.sqrt_pos.mpr hνpos
  have hs2 : s * s = ν := hsdef ▸ Real.mul_self_sqrt hν0
  obtain ⟨w, hwdef⟩ : ∃ w : ι → ℂ, w = ((s⁻¹ : ℝ) : ℂ) • (X *ᵥ u) := ⟨_, rfl⟩
  have hw1 : nsq w = 1 := by
    rw [hwdef, nsq_smul, Complex.normSq_ofReal, hXu, ← hs2]
    field_simp
  have hPX : P * X = X := by rw [hXdef, ← Matrix.mul_assoc, hPP]
  have hPw : P *ᵥ w = w := by
    rw [hwdef, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPX]
  have hXh : Xᴴ = Q * P := by rw [hXdef, Matrix.conjTranspose_mul, hQh, hPh]
  have hQN : Q * (Xᴴ * X) = Xᴴ * X := by
    rw [hXh, hXdef]
    simp only [← Matrix.mul_assoc]
    rw [hQQ]
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  have hQu : Q *ᵥ u = u := by
    have h1 : Q *ᵥ ((Xᴴ * X) *ᵥ u) = (Xᴴ * X) *ᵥ u := by rw [Matrix.mulVec_mulVec, hQN]
    rw [hNu, Matrix.mulVec_smul] at h1
    exact smul_right_injective _ hνc h1
  have hXu' : X *ᵥ u = (s : ℂ) • w := by
    rw [hwdef, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one,
      one_smul]
  have hPu : P *ᵥ u = X *ᵥ u := by rw [hXdef, ← Matrix.mulVec_mulVec, hQu]
  have hQw : Q *ᵥ w = (s : ℂ) • u := by
    have h1 : Xᴴ *ᵥ w = Q *ᵥ w := by rw [hXh, ← Matrix.mulVec_mulVec, hPw]
    have h2 : Xᴴ *ᵥ w = (s : ℂ) • u := by
      rw [hwdef, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hNu, smul_smul, ← Complex.ofReal_mul,
        ← hs2]
      congr 1
      field_simp
    rw [← h1, h2]
  have hA1 : cip w (A *ᵥ u) = (s : ℂ) * cip u (A *ᵥ u) := by
    have e1 : A *ᵥ u = Q *ᵥ (A *ᵥ u) := by
      conv_lhs => rw [← hQu]
      rw [Matrix.mulVec_mulVec, hAQ, ← Matrix.mulVec_mulVec]
    rw [show cip w (A *ᵥ u) = cip w (Q *ᵥ (A *ᵥ u)) by rw [← e1]]
    rw [cip_mulVec, hQh, hQw, cip_smul_left, Complex.star_def, Complex.conj_ofReal]
  have hB1 : cip w (B *ᵥ u) = (s : ℂ) * star (cip w (B *ᵥ w)) := by
    have e1 : cip w (B *ᵥ u) = cip w (P *ᵥ (B *ᵥ u)) := by
      rw [cip_mulVec w P, hPh, hPw]
    rw [e1, Matrix.mulVec_mulVec, ← hBP, ← Matrix.mulVec_mulVec, cip_mulVec, hBh, hPu, hXu',
      cip_smul_right, cip_swap]
  have hre_A : s * κ ≤ (cip w (A *ᵥ u)).re := by
    rw [hA1]
    have := hQA u hQu
    rw [hu1, mul_one] at this
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left this hs.le
  have hre_B : (cip w (B *ᵥ u)).re ≤ s * l := by
    rw [hB1, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
    have := hPB w hPw
    rw [hw1, mul_one] at this
    exact mul_le_mul_of_nonneg_left this hs.le
  have hdiff : s * (κ - l) ≤ (cip w ((A - B) *ᵥ u)).re := by
    rw [Matrix.sub_mulVec, cip_sub_right, Complex.sub_re]
    nlinarith
  have hCS : (cip w ((A - B) *ᵥ u)).re ≤ opNorm (A - B) := by
    calc (cip w ((A - B) *ᵥ u)).re ≤ ‖cip w ((A - B) *ᵥ u)‖ := Complex.re_le_norm _
      _ ≤ Real.sqrt (nsq w) * Real.sqrt (nsq ((A - B) *ᵥ u)) := norm_cip_le _ _
      _ ≤ 1 * (opNorm (A - B) * Real.sqrt (nsq u)) := by
          rw [hw1, Real.sqrt_one]
          exact mul_le_mul_of_nonneg_left (norm_mulVec_le _ _) zero_le_one
      _ = opNorm (A - B) := by rw [hu1, Real.sqrt_one, mul_one, one_mul]
  rw [le_div_iff₀ hκl']
  linarith

end Core

lemma kron_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (R : Type*) [Fintype R]
    [DecidableEq R] : opNorm (M ⊗ₖ (1 : Matrix R R ℂ)) ≤ opNorm M := by
  apply opNorm_le_of _ _ (opNorm_nonneg M)
  intro v hv
  have hentry : ∀ i r, ((M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ v) (i, r) = (M *ᵥ (fun j => v (j, r))) i := by
    intro i r
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp
  have key : nsq ((M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ v) = ∑ r, nsq (M *ᵥ (fun j => v (j, r))) := by
    unfold nsq
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [hentry]
  have hsum : ∑ r, nsq (fun j => v (j, r)) = 1 := by
    rw [← hv]
    unfold nsq
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hbound : ∀ r, nsq (M *ᵥ (fun j => v (j, r))) ≤ opNorm M ^ 2 * nsq (fun j => v (j, r)) := by
    intro r
    have h := norm_mulVec_le M (fun j => v (j, r))
    have h0 := Real.sqrt_nonneg (nsq (M *ᵥ (fun j => v (j, r))))
    have h2 := mul_self_le_mul_self h0 h
    rw [Real.mul_self_sqrt (nsq_nonneg _)] at h2
    calc nsq (M *ᵥ (fun j => v (j, r))) ≤ (opNorm M * Real.sqrt (nsq (fun j => v (j, r)))) *
          (opNorm M * Real.sqrt (nsq (fun j => v (j, r)))) := h2
      _ = opNorm M ^ 2 * nsq (fun j => v (j, r)) := by
          have := Real.mul_self_sqrt (nsq_nonneg (fun j => v (j, r)))
          nlinarith [this]
  rw [key]
  calc Real.sqrt (∑ r, nsq (M *ᵥ (fun j => v (j, r)))) ≤
      Real.sqrt (∑ r, opNorm M ^ 2 * nsq (fun j => v (j, r))) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum (fun r _ => hbound r))
    _ = opNorm M := by
        rw [← Finset.mul_sum, hsum, mul_one, Real.sqrt_sq (opNorm_nonneg M)]

end A4L4

open A4L4 in
/-- **Lemma 4 (Spectral perturbation)** (arXiv:2608.18841v2, Lemma 4, p. 36). -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (κ l : ℝ) (hκl : l < κ) :
    opNormInf (projLE B l * projGE A κ) ≤ opNormInf (A - B) / (κ - l) ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R],
        opNormInf ((projLE B l ⊗ₖ (1 : Matrix R R ℂ)) * (projGE A κ ⊗ₖ (1 : Matrix R R ℂ))) ≤
          opNormInf (A - B) / (κ - l) := by
  have h1 : opNormInf (projLE B l * projGE A κ) ≤ opNormInf (A - B) / (κ - l) :=
    core_bound A B (projLE B l) (projGE A κ) κ l hκl (proj_herm hA _) (proj_idem hA _)
      (proj_comm hA _) (proj_herm hB _) (proj_idem hB _) (proj_comm hB _) hB
      (fun u hu => proj_quad_ge hA κ u hu) (fun w hw => proj_quad_le hB l w hw)
  refine ⟨h1, fun R _ _ => ?_⟩
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  exact le_trans (kron_one_le _ R) h1
