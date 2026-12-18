-- Prove2me | solution 1 for DecCosetMoE.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:42:09.992923+00:00
-- url     : https://prove2.me/submissions/4a63e5fd-ad18-4f12-8f8a-16a9649a52b1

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


namespace A4L13

open QiOPoQ.Supplement A4L4

section Tool

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma nsq_eq_cip_re (x : ι → ℂ) : nsq x = (cip x x).re := by
  rw [cip_self, Complex.ofReal_re]

lemma nsq_add (x y : ι → ℂ) : nsq (x + y) = nsq x + nsq y + 2 * (cip x y).re := by
  rw [nsq_eq_cip_re, nsq_eq_cip_re x, nsq_eq_cip_re y]
  unfold cip
  simp only [Pi.add_apply, star_add, Complex.re_sum]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h : (star (y i) * x i).re = (star (x i) * y i).re := by
    rw [← Complex.conj_re (star (x i) * y i)]
    simp [Complex.star_def, mul_comm]
  have e : (star (x i) + star (y i)) * (x i + y i) =
      star (x i) * x i + star (y i) * y i + star (x i) * y i + star (y i) * x i := by ring
  rw [e]
  simp only [Complex.add_re]
  rw [h]
  ring

lemma sqrt_nsq_add_le (x y : ι → ℂ) :
    Real.sqrt (nsq (x + y)) ≤ Real.sqrt (nsq x) + Real.sqrt (nsq y) := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := norm_cip_le x y
  have h2 : (cip x y).re ≤ ‖cip x y‖ := Complex.re_le_norm _
  have hx := Real.sq_sqrt (nsq_nonneg x)
  have hy := Real.sq_sqrt (nsq_nonneg y)
  rw [nsq_add]
  nlinarith [Real.sqrt_nonneg (nsq x), Real.sqrt_nonneg (nsq y)]

lemma opNorm_add_le {κ : Type*} [Fintype κ] (M N : Matrix ι κ ℂ) :
    opNorm (M + N) ≤ opNorm M + opNorm N := by
  apply opNorm_le_of _ _ (add_nonneg (opNorm_nonneg _) (opNorm_nonneg _))
  intro v hv
  rw [Matrix.add_mulVec]
  refine le_trans (sqrt_nsq_add_le _ _) ?_
  have h1 := le_opNorm M v hv
  have h2 := le_opNorm N v hv
  linarith

lemma opNorm_smul_le {κ : Type*} [Fintype κ] (c : ℂ) (M : Matrix ι κ ℂ) :
    opNorm (c • M) ≤ ‖c‖ * opNorm M := by
  apply opNorm_le_of _ _ (mul_nonneg (norm_nonneg _) (opNorm_nonneg _))
  intro v hv
  rw [Matrix.smul_mulVec, nsq_smul, Real.sqrt_mul (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (le_opNorm M v hv) (norm_nonneg _)

lemma opNorm_mul_le {κ μ : Type*} [Fintype κ] [Fintype μ] (M : Matrix ι κ ℂ)
    (N : Matrix κ μ ℂ) : opNorm (M * N) ≤ opNorm M * opNorm N := by
  apply opNorm_le_of _ _ (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _))
  intro v hv
  rw [← Matrix.mulVec_mulVec]
  refine le_trans (norm_mulVec_le M _) ?_
  exact mul_le_mul_of_nonneg_left (le_opNorm N v hv) (opNorm_nonneg _)

lemma opNorm_zero_le {κ : Type*} [Fintype κ] : opNorm (0 : Matrix ι κ ℂ) ≤ 0 := by
  apply opNorm_le_of _ _ le_rfl
  intro v _
  simp [nsq]

lemma opNorm_sum_le {α κ : Type*} [Fintype κ] (s : Finset α) (f : α → Matrix ι κ ℂ) :
    opNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, opNorm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using opNorm_zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (opNorm_add_le _ _) (by linarith)

lemma nsq_mulVec_unitary (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (z : ι → ℂ) :
    nsq (U *ᵥ z) = nsq z := by
  have h : cip (U *ᵥ z) (U *ᵥ z) = cip z z := by
    rw [cip_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [cip_self, cip_self] at h
  exact_mod_cast h

lemma opNorm_diag_le (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (d : ι → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ j, ‖d j‖ ≤ c) : opNorm (U * Matrix.diagonal d * Uᴴ) ≤ c := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  apply opNorm_le_of _ _ hc
  intro v hv
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, nsq_mulVec_unitary U hU]
  have hy : nsq (Uᴴ *ᵥ v) = 1 := by rw [nsq_unitary U hU' v, hv]
  rw [Real.sqrt_le_left hc]
  calc nsq (Matrix.diagonal d *ᵥ (Uᴴ *ᵥ v))
      = ∑ j, ‖d j‖ ^ 2 * Complex.normSq ((Uᴴ *ᵥ v) j) := by
        unfold nsq
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Matrix.mulVec_diagonal, Complex.normSq_mul, Complex.normSq_eq_norm_sq (d j)]
    _ ≤ ∑ j, c ^ 2 * Complex.normSq ((Uᴴ *ᵥ v) j) := by
        refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right ?_
          (Complex.normSq_nonneg _))
        exact pow_le_pow_left₀ (norm_nonneg _) (h j) 2
    _ = c ^ 2 := by
        rw [← Finset.mul_sum]
        have : ∑ j, Complex.normSq ((Uᴴ *ᵥ v) j) = 1 := hy
        rw [this, mul_one]

lemma nsq_eigvec {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (j : ι) :
    nsq (⇑(hA.eigenvectorBasis j) : ι → ℂ) = 1 := by
  have h := congrFun (congrFun (star_mul_U hA) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ((nsq (⇑(hA.eigenvectorBasis j) : ι → ℂ) : ℝ) : ℂ) = 1 := by
    rw [← h]
    unfold nsq
    push_cast
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
    simp only [Umat, Matrix.IsHermitian.eigenvectorUnitary_apply]
    rfl
  exact_mod_cast h2

/-- The quadratic form. -/
noncomputable def qf (M : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ := (cip x (M *ᵥ x)).re

lemma eig_qf {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (j : ι) :
    qf A (⇑(hA.eigenvectorBasis j) : ι → ℂ) = hA.eigenvalues j := by
  unfold qf
  rw [hA.mulVec_eigenvectorBasis]
  have : (hA.eigenvalues j • (⇑(hA.eigenvectorBasis j) : ι → ℂ)) =
      ((hA.eigenvalues j : ℝ) : ℂ) • (⇑(hA.eigenvectorBasis j) : ι → ℂ) := by
    ext k; simp [Complex.real_smul]
  rw [this, cip_smul_right, cip_self, nsq_eigvec hA j]
  simp

/-- A Hermitian matrix with `|⟨x,Ex⟩| ≤ ‖x‖²` has norm at most one. -/
lemma opNorm_le_one_of_qf {E : Matrix ι ι ℂ} (hE : E.IsHermitian)
    (h : ∀ x, |qf E x| ≤ nsq x) : opNorm E ≤ 1 := by
  have he := spec_A hE
  rw [he]
  apply opNorm_diag_le _ (star_mul_U hE) _ 1 zero_le_one
  intro j
  have := h (⇑(hE.eigenvectorBasis j) : ι → ℂ)
  rw [eig_qf hE j, nsq_eigvec hE j] at this
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact this

lemma cip_add_right (x y z : ι → ℂ) : cip x (y + z) = cip x y + cip x z := by
  unfold cip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.add_apply]
  ring

lemma cip_add_left (x y z : ι → ℂ) : cip (x + y) z = cip x z + cip y z := by
  unfold cip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.add_apply, star_add]
  ring

lemma cip_neg_left (x y : ι → ℂ) : cip (-x) y = -cip x y := by
  unfold cip
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.neg_apply, star_neg]
  ring

lemma cip_neg_right (x y : ι → ℂ) : cip x (-y) = -cip x y := by
  unfold cip
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.neg_apply]
  ring

lemma re_cip_swap (x y : ι → ℂ) : (cip y x).re = (cip x y).re := by
  rw [cip_swap, Complex.star_def, Complex.conj_re]

lemma re_cip_herm (M : Matrix ι ι ℂ) (hM : Mᴴ = M) (x y : ι → ℂ) :
    (cip y (M *ᵥ x)).re = (cip x (M *ᵥ y)).re := by
  rw [cip_mulVec, hM, re_cip_swap]

lemma qf_add (M N : Matrix ι ι ℂ) (x : ι → ℂ) : qf (M + N) x = qf M x + qf N x := by
  unfold qf
  rw [Matrix.add_mulVec, cip_add_right, Complex.add_re]

lemma qf_sub (M N : Matrix ι ι ℂ) (x : ι → ℂ) : qf (M - N) x = qf M x - qf N x := by
  unfold qf
  rw [Matrix.sub_mulVec, cip_sub_right, Complex.sub_re]

lemma qf_smul (r : ℝ) (M : Matrix ι ι ℂ) (x : ι → ℂ) : qf ((r : ℂ) • M) x = r * qf M x := by
  unfold qf
  rw [Matrix.smul_mulVec, cip_smul_right, Complex.re_ofReal_mul]

lemma qf_one (x : ι → ℂ) : qf 1 x = nsq x := by
  unfold qf
  rw [Matrix.one_mulVec, cip_self, Complex.ofReal_re]

lemma qf_add_vec (M : Matrix ι ι ℂ) (hM : Mᴴ = M) (x y : ι → ℂ) :
    qf M (x + y) = qf M x + qf M y + 2 * (cip x (M *ᵥ y)).re := by
  unfold qf
  rw [Matrix.mulVec_add, cip_add_left, cip_add_right, cip_add_right]
  simp only [Complex.add_re]
  rw [re_cip_herm M hM y x]
  ring

lemma qf_sub_vec (M : Matrix ι ι ℂ) (hM : Mᴴ = M) (x y : ι → ℂ) :
    qf M (x - y) = qf M x + qf M y - 2 * (cip x (M *ᵥ y)).re := by
  have h := qf_add_vec M hM x (-y)
  rw [← sub_eq_add_neg] at h
  rw [h]
  unfold qf
  rw [Matrix.mulVec_neg, cip_neg_left, cip_neg_right, cip_neg_right, neg_neg]
  simp only [Complex.neg_re]
  ring

lemma qf_neg_vec (M : Matrix ι ι ℂ) (x : ι → ℂ) : qf M (-x) = qf M x := by
  unfold qf
  rw [Matrix.mulVec_neg, cip_neg_left, cip_neg_right, neg_neg]

lemma diag_add (U : Matrix ι ι ℂ) (d e : ι → ℂ) :
    U * Matrix.diagonal d * Uᴴ + U * Matrix.diagonal e * Uᴴ =
      U * Matrix.diagonal (fun j => d j + e j) * Uᴴ := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]

lemma diag_smul (U : Matrix ι ι ℂ) (c : ℂ) (d : ι → ℂ) :
    c • (U * Matrix.diagonal d * Uᴴ) = U * Matrix.diagonal (fun j => c * d j) * Uᴴ := by
  rw [show (fun j => c * d j) = c • d from rfl, Matrix.diagonal_smul, Matrix.mul_smul,
    Matrix.smul_mul]

lemma diag_sum {α : Type*} (U : Matrix ι ι ℂ) (s : Finset α) (c : α → ℂ) (d : α → ι → ℂ) :
    ∑ a ∈ s, c a • (U * Matrix.diagonal (d a) * Uᴴ) =
      U * Matrix.diagonal (fun j => ∑ a ∈ s, c a * d a j) * Uᴴ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, diag_smul, diag_add]
    congr 3
    funext j
    rw [Finset.sum_insert ha]

lemma diag_one (U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1) :
    (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
  rw [Matrix.diagonal_one, Matrix.mul_one, hU]

end Tool

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma diag_sub (U : Matrix ι ι ℂ) (d e : ι → ℂ) :
    U * Matrix.diagonal d * Uᴴ - U * Matrix.diagonal e * Uᴴ =
      U * Matrix.diagonal (fun j => d j - e j) * Uᴴ := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]

lemma geom_identity (q b : ℝ) (L : ℕ) (hq0 : 0 < q) (hq1 : q < 1) (hb : |b| ≤ 1) :
    ∑ l ∈ Finset.range L, (1 - q) * q ^ l * b ^ l + (1 - q) * q ^ L * b ^ L / (1 - q * b) =
      (1 - q) / (1 - q * b) := by
  have hqb : |q * b| < 1 := by
    rw [abs_mul, abs_of_pos hq0]
    calc q * |b| ≤ q * 1 := mul_le_mul_of_nonneg_left hb hq0.le
      _ < 1 := by linarith
  have hne : q * b ≠ 1 := by
    intro h; rw [h] at hqb; simp at hqb
  have hpos : 0 < 1 - q * b := by
    have := (abs_lt.mp hqb).2; linarith
  have hgs := geom_sum_eq hne L
  have e1 : ∑ l ∈ Finset.range L, (1 - q) * q ^ l * b ^ l =
      (1 - q) * ∑ l ∈ Finset.range L, (q * b) ^ l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [mul_pow]; ring
  rw [e1, hgs]
  have hne' : q * b - 1 ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  rw [mul_pow]
  ring

lemma main_core (EB EC EBC : Matrix ι ι ℂ) (hB : EB.IsHermitian) (hC : EC.IsHermitian)
    (hBC : EBC.IsHermitian)
    (h1 : ∀ x, 0 ≤ nsq x + qf EB x + qf EC x + qf EBC x)
    (h2 : ∀ x, 0 ≤ nsq x + qf EB x - qf EC x - qf EBC x)
    (h3 : ∀ x, 0 ≤ nsq x - qf EB x + qf EC x - qf EBC x)
    (h4 : ∀ x, 0 ≤ nsq x - qf EB x - qf EC x + qf EBC x)
    (γ : ℝ) (hγ : 0 ≤ γ) (hnorm : ∀ l : ℕ, opNorm (EB * EBC ^ l * EC) ≤ γ)
    (lam : ℝ) (hlam : 0 < lam) (ψ : ι → ℂ) (hψ1 : nsq ψ = 1)
    (hψ : (EB + EC + EBC - 1) *ᵥ ψ = ((2 * lam : ℝ) : ℂ) • ψ) :
    lam ^ 2 ≤ γ := by
  have hBn : opNorm EB ≤ 1 := opNorm_le_one_of_qf hB (fun x =>
    abs_le.mpr ⟨by linarith [h1 x, h2 x], by linarith [h3 x, h4 x]⟩)
  have hCn : opNorm EC ≤ 1 := opNorm_le_one_of_qf hC (fun x =>
    abs_le.mpr ⟨by linarith [h1 x, h3 x], by linarith [h2 x, h4 x]⟩)
  have hBCq : ∀ x, |qf EBC x| ≤ nsq x := fun x =>
    abs_le.mpr ⟨by linarith [h1 x, h4 x], by linarith [h2 x, h3 x]⟩
  obtain ⟨V, hVdef⟩ : ∃ V, V = Umat hBC := ⟨_, rfl⟩
  have hV : Vᴴ * V = 1 := hVdef ▸ star_mul_U hBC
  have hV' : V * Vᴴ = 1 := hVdef ▸ U_mul_star hBC
  obtain ⟨β, hβdef⟩ : ∃ β, β = hBC.eigenvalues := ⟨_, rfl⟩
  have hβ : ∀ j, |β j| ≤ 1 := by
    intro j
    have := hBCq (⇑(hBC.eigenvectorBasis j) : ι → ℂ)
    rw [eig_qf hBC j, nsq_eigvec hBC j] at this
    rw [hβdef]; exact this
  have hEBC : EBC = V * Matrix.diagonal (fun j => ((β j : ℝ) : ℂ)) * Vᴴ := by
    rw [hVdef, hβdef]; exact spec_A hBC
  -- the resolvent
  obtain ⟨dM, hdMdef⟩ : ∃ dM : ι → ℝ, dM = fun j => 2 * lam + 1 - β j := ⟨_, rfl⟩
  have hdM : ∀ j, 2 * lam ≤ dM j := by
    intro j; rw [hdMdef]; have := (abs_le.mp (hβ j)).2; simp only; linarith
  have hdMpos : ∀ j, 0 < dM j := fun j => lt_of_lt_of_le (by linarith) (hdM j)
  obtain ⟨Minv, hMinvdef⟩ : ∃ Minv : Matrix ι ι ℂ,
      Minv = V * Matrix.diagonal (fun j => ((1 / dM j : ℝ) : ℂ)) * Vᴴ := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F : Matrix ι ι ℂ,
      F = V * Matrix.diagonal (fun j => ((2 * lam / dM j : ℝ) : ℂ)) * Vᴴ := ⟨_, rfl⟩
  obtain ⟨Mm, hMmdef⟩ : ∃ Mm : Matrix ι ι ℂ,
      Mm = V * Matrix.diagonal (fun j => ((dM j : ℝ) : ℂ)) * Vᴴ := ⟨_, rfl⟩
  have hMm : Mm = ((2 * lam : ℝ) : ℂ) • 1 + (1 - EBC) := by
    rw [hEBC, diag_one V hV', diag_smul, diag_sub, diag_add, hMmdef]
    congr 3
    funext j
    rw [hdMdef]
    push_cast
    ring
  have hFM : F * Mm = ((2 * lam : ℝ) : ℂ) • 1 := by
    rw [hFdef, hMmdef, diag_mul_diag V hV, diag_one V hV', diag_smul]
    congr 3
    funext j
    have := (hdMpos j).ne'
    push_cast
    field_simp
  have hMMinv : Mm * Minv = 1 := by
    rw [hMinvdef, hMmdef, diag_mul_diag V hV, diag_one V hV']
    congr 3
    funext j
    have := (hdMpos j).ne'
    push_cast
    field_simp
  have hF : F = ((2 * lam : ℝ) : ℂ) • Minv := by
    rw [hFdef, hMinvdef, diag_smul]
    congr 3
    funext j
    push_cast
    ring
  have hFh : Fᴴ = F := by rw [hFdef]; exact diag_herm _ _
  have hMinvh : Minvᴴ = Minv := by rw [hMinvdef]; exact diag_herm _ _
  obtain ⟨R, hRdef⟩ : ∃ R : Matrix ι ι ℂ, R = EB - EC := ⟨_, rfl⟩
  have hRh : Rᴴ = R := by rw [hRdef, Matrix.conjTranspose_sub, hB.eq, hC.eq]
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : Matrix ι ι ℂ, Δ = 1 - EBC := ⟨_, rfl⟩
  have hΔh : Δᴴ = Δ := by rw [hΔdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hBC.eq]
  have hΔRh : (Δ + R)ᴴ = Δ + R := by rw [Matrix.conjTranspose_add, hΔh, hRh]
  have hΔRh' : (Δ - R)ᴴ = Δ - R := by rw [Matrix.conjTranspose_sub, hΔh, hRh]
  have hqΔR : ∀ x, 0 ≤ qf (Δ + R) x := by
    intro x; rw [hΔdef, hRdef, qf_add, qf_sub, qf_one, qf_sub]; linarith [h2 x]
  have hqΔR' : ∀ x, 0 ≤ qf (Δ - R) x := by
    intro x; rw [hΔdef, hRdef, qf_sub, qf_sub, qf_one, qf_sub]; linarith [h3 x]
  have hqMm : ∀ x, qf Mm x = 2 * lam * nsq x + qf Δ x := by
    intro x; rw [hMm, qf_add, qf_smul, qf_one, hΔdef]
  have hRswap : ∀ ξ w, cip (R *ᵥ ξ) w = cip ξ (R *ᵥ w) := by
    intro ξ w; rw [cip_mulVec ξ R w, hRh]
  -- Step 3: `R M⁻¹ R ≤ Δ`
  have step3 : ∀ ξ, qf (R * Minv * R) ξ ≤ qf Δ ξ := by
    intro ξ
    obtain ⟨z, hzdef⟩ : ∃ z, z = Minv *ᵥ (R *ᵥ ξ) := ⟨_, rfl⟩
    have e1 := hqΔR (ξ + -z)
    have e2 := hqΔR' (ξ - -z)
    rw [qf_add_vec _ hΔRh, qf_add, qf_add, Matrix.add_mulVec, cip_add_right,
      Complex.add_re] at e1
    rw [qf_sub_vec _ hΔRh', qf_sub, qf_sub, Matrix.sub_mulVec, cip_sub_right,
      Complex.sub_re] at e2
    have hX : (cip ξ (R *ᵥ z)).re = qf (R * Minv * R) ξ := by
      unfold qf
      rw [hzdef, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hRz : (cip ξ (R *ᵥ -z)).re = -qf (R * Minv * R) ξ := by
      rw [Matrix.mulVec_neg, cip_neg_right, Complex.neg_re, hX]
    have hMz : qf Mm z = qf (R * Minv * R) ξ := by
      unfold qf
      rw [hzdef, Matrix.mulVec_mulVec (R *ᵥ ξ) Mm Minv, hMMinv, Matrix.one_mulVec, re_cip_swap,
        hRswap, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hqz := hqMm z
    have hnz := nsq_nonneg z
    rw [qf_neg_vec, qf_neg_vec] at e1 e2
    nlinarith
  -- Steps 4–6
  have hMψ : Mm *ᵥ ψ = EB *ᵥ ψ + EC *ᵥ ψ := by
    have h := hψ
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] at h
    rw [hMm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← h]
    abel
  have q1 : qf F (EB *ᵥ ψ + EC *ᵥ ψ) = 2 * lam * (2 * lam + qf Δ ψ) := by
    rw [← hMψ]
    unfold qf
    rw [Matrix.mulVec_mulVec, hFM, Matrix.smul_mulVec, Matrix.one_mulVec, cip_smul_right,
      Complex.re_ofReal_mul, re_cip_swap]
    have := hqMm ψ
    unfold qf at this
    rw [this, hψ1]
    ring
  have q2 : qf F (EB *ᵥ ψ - EC *ᵥ ψ) ≤ 2 * lam * qf Δ ψ := by
    rw [← Matrix.sub_mulVec, ← hRdef]
    have e : qf F (R *ᵥ ψ) = 2 * lam * qf (R * Minv * R) ψ := by
      unfold qf
      rw [hRswap, hF, Matrix.smul_mulVec, Matrix.mulVec_smul, cip_smul_right,
        Complex.re_ofReal_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [e]
    exact mul_le_mul_of_nonneg_left (step3 ψ) (by linarith)
  have q3 := qf_add_vec F hFh (EB *ᵥ ψ) (EC *ᵥ ψ)
  have q4 := qf_sub_vec F hFh (EB *ᵥ ψ) (EC *ᵥ ψ)
  have hkey : lam ^ 2 ≤ (cip ψ ((EB * F * EC) *ᵥ ψ)).re := by
    have e : (cip (EB *ᵥ ψ) (F *ᵥ (EC *ᵥ ψ))).re = (cip ψ ((EB * F * EC) *ᵥ ψ)).re := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cip_mulVec ψ EB, hB.eq]
    rw [← e]
    nlinarith
  have hCS : (cip ψ ((EB * F * EC) *ᵥ ψ)).re ≤ opNorm (EB * F * EC) := by
    calc (cip ψ ((EB * F * EC) *ᵥ ψ)).re ≤ ‖cip ψ ((EB * F * EC) *ᵥ ψ)‖ := Complex.re_le_norm _
      _ ≤ Real.sqrt (nsq ψ) * Real.sqrt (nsq ((EB * F * EC) *ᵥ ψ)) := norm_cip_le _ _
      _ ≤ Real.sqrt (nsq ψ) * (opNorm (EB * F * EC) * Real.sqrt (nsq ψ)) :=
          mul_le_mul_of_nonneg_left (norm_mulVec_le _ _) (Real.sqrt_nonneg _)
      _ = opNorm (EB * F * EC) := by rw [hψ1, Real.sqrt_one]; ring
  -- Step 7: the Neumann series
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = 1 / (1 + 2 * lam) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hqdef]; positivity
  have hq1 : q < 1 := by
    rw [hqdef, div_lt_one (by linarith)]; linarith
  have hpow : ∀ l : ℕ, EBC ^ l = V * Matrix.diagonal (fun j => ((β j ^ l : ℝ) : ℂ)) * Vᴴ := by
    intro l
    induction l with
    | zero =>
      rw [pow_zero, diag_one V hV']
      simp
    | succ l ih =>
      rw [pow_succ, ih, hEBC, diag_mul_diag V hV]
      congr 3
      funext j
      push_cast
      ring
  have hbound : ∀ L : ℕ, opNorm (EB * F * EC) ≤ γ + q ^ L := by
    intro L
    obtain ⟨FL, hFLdef⟩ : ∃ FL : Matrix ι ι ℂ,
        FL = ∑ l ∈ Finset.range L, (((1 - q) * q ^ l : ℝ) : ℂ) • EBC ^ l := ⟨_, rfl⟩
    obtain ⟨TL, hTLdef⟩ : ∃ TL : Matrix ι ι ℂ, TL = V * Matrix.diagonal
        (fun j => (((1 - q) * q ^ L * β j ^ L / (1 - q * β j) : ℝ) : ℂ)) * Vᴴ := ⟨_, rfl⟩
    have hsplit : F = FL + TL := by
      have hFL : FL = V * Matrix.diagonal (fun j =>
          ∑ l ∈ Finset.range L, (((1 - q) * q ^ l : ℝ) : ℂ) * ((β j ^ l : ℝ) : ℂ)) * Vᴴ := by
        rw [hFLdef, ← diag_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [hpow l]
      rw [hFL, hTLdef, diag_add, hFdef]
      congr 3
      funext j
      have hg := geom_identity q (β j) L hq0 hq1 (hβ j)
      have hval : 2 * lam / dM j = (1 - q) / (1 - q * β j) := by
        have hpos : 0 < 2 * lam + 1 - β j := by
          have := hdMpos j
          rw [hdMdef] at this
          simpa using this
        have hne : 2 * lam + 1 - β j ≠ 0 := hpos.ne'
        have h1 : (1 + 2 * lam) ≠ 0 := by linarith
        have h2 : 1 + 2 * lam - β j ≠ 0 := by linarith
        have hden : 1 - 1 / (1 + 2 * lam) * β j ≠ 0 := by
          rw [show 1 - 1 / (1 + 2 * lam) * β j = (1 + 2 * lam - β j) / (1 + 2 * lam) by
            field_simp]
          exact div_ne_zero h2 h1
        rw [hqdef, hdMdef]
        simp only
        rw [div_eq_div_iff hne hden]
        field_simp
        ring
      rw [hval, ← hg]
      push_cast
      rfl
    have hFLn : opNorm (EB * FL * EC) ≤ γ := by
      have e : EB * FL * EC =
          ∑ l ∈ Finset.range L, (((1 - q) * q ^ l : ℝ) : ℂ) • (EB * EBC ^ l * EC) := by
        rw [hFLdef, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [e]
      refine le_trans (opNorm_sum_le _ _) ?_
      calc ∑ l ∈ Finset.range L, opNorm ((((1 - q) * q ^ l : ℝ) : ℂ) • (EB * EBC ^ l * EC))
          ≤ ∑ l ∈ Finset.range L, (1 - q) * q ^ l * γ := by
            refine Finset.sum_le_sum (fun l _ => ?_)
            refine le_trans (opNorm_smul_le _ _) ?_
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (by linarith) (pow_nonneg hq0.le l))]
            exact mul_le_mul_of_nonneg_left (hnorm l) (mul_nonneg (by linarith) (pow_nonneg hq0.le l))
        _ = (1 - q ^ L) * γ := by
            rw [← Finset.sum_mul]
            congr 1
            rw [← Finset.mul_sum, geom_sum_eq (ne_of_lt hq1) L]
            have : q - 1 ≠ 0 := by linarith
            field_simp
            ring
        _ ≤ γ := by
            have : 0 ≤ q ^ L := pow_nonneg hq0.le L
            nlinarith
    have hTLn : opNorm TL ≤ q ^ L := by
      rw [hTLdef]
      apply opNorm_diag_le V hV _ _ (pow_nonneg hq0.le L)
      intro j
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hb := hβ j
      have hden : 1 - q ≤ 1 - q * β j := by
        have := (abs_le.mp hb).2
        nlinarith
      have hden0 : 0 < 1 - q := by linarith
      rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hden0, abs_of_pos hq0,
        abs_of_pos (lt_of_lt_of_le hden0 hden), div_le_iff₀ (lt_of_lt_of_le hden0 hden)]
      have hbL : |β j| ^ L ≤ 1 := pow_le_one₀ (abs_nonneg _) hb
      have hqL : 0 ≤ q ^ L := pow_nonneg hq0.le L
      calc (1 - q) * q ^ L * |β j| ^ L ≤ (1 - q) * q ^ L * 1 :=
            mul_le_mul_of_nonneg_left hbL (mul_nonneg hden0.le hqL)
        _ = q ^ L * (1 - q) := by ring
        _ ≤ q ^ L * (1 - q * β j) := mul_le_mul_of_nonneg_left hden hqL
    have e2 : EB * F * EC = EB * FL * EC + EB * TL * EC := by
      rw [hsplit, Matrix.mul_add, Matrix.add_mul]
    rw [e2]
    refine le_trans (opNorm_add_le _ _) ?_
    have h3 : opNorm (EB * TL * EC) ≤ q ^ L := by
      calc opNorm (EB * TL * EC) ≤ opNorm (EB * TL) * opNorm EC := opNorm_mul_le _ _
        _ ≤ (opNorm EB * opNorm TL) * opNorm EC :=
            mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
        _ ≤ (1 * q ^ L) * 1 := by
            apply mul_le_mul _ hCn (opNorm_nonneg _) (by positivity)
            exact mul_le_mul hBn hTLn (opNorm_nonneg _) zero_le_one
        _ = q ^ L := by ring
    linarith
  have hfin : opNorm (EB * F * EC) ≤ γ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hcon) hq1
    have := hbound L
    linarith
  linarith

end Main

end A4L13

namespace A4L13

open QiOPoQ.Supplement A4L4

lemma posPart_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    DecCosetMoE.posPart M = Umat hM *
      Matrix.diagonal (fun i => ((max (hM.eigenvalues i) 0 : ℝ) : ℂ)) * (Umat hM)ᴴ := by
  unfold DecCosetMoE.posPart
  rw [dif_pos hM]
  ext x y
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  simp only [Umat, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.smul_apply, ketbra,
    Matrix.of_apply, smul_eq_mul]
  ring

end A4L13

open A4L4 A4L13 QiOPoQ.Supplement in
/-- **Lemma 13** (arXiv:2608.18841v2, p. 70). -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (EB EC EBC : Matrix ι ι ℂ)
    (hB : EB.IsHermitian) (hC : EC.IsHermitian) (hBC : EBC.IsHermitian)
    (hΓ : ∀ α β : ZMod 2,
      ((1 / 4 : ℂ) • (1 + sgn α • EB + sgn β • EC + (sgn α * sgn β) • EBC)).PosSemidef)
    (γ : ℝ) (hγ : 0 ≤ γ) (hnorm : ∀ l : ℕ, opNormInf (EB * EBC ^ l * EC) ≤ γ) :
    opNormInf (DecCosetMoE.posPart ((1 / 2 : ℂ) • (EB + EC + EBC - 1))) ^ 2 ≤ γ := by
  have hsg : ∀ b : ZMod 2, sgn b = ((if b = 0 then 1 else -1 : ℝ) : ℂ) := by
    intro b; unfold sgn; split_ifs <;> simp
  have hq : ∀ (α β : ZMod 2) (x : ι → ℂ), 0 ≤ nsq x + (if α = 0 then 1 else -1 : ℝ) * qf EB x +
      (if β = 0 then 1 else -1 : ℝ) * qf EC x +
      ((if α = 0 then 1 else -1 : ℝ) * (if β = 0 then 1 else -1 : ℝ)) * qf EBC x := by
    intro α β x
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hΓ α β)).2 x
    have h' : 0 ≤ (star x ⬝ᵥ (((1 / 4 : ℂ) • (1 + sgn α • EB + sgn β • EC +
        (sgn α * sgn β) • EBC)) *ᵥ x)).re := (Complex.nonneg_iff.mp h).1
    have e : (star x ⬝ᵥ (((1 / 4 : ℂ) • (1 + sgn α • EB + sgn β • EC +
        (sgn α * sgn β) • EBC)) *ᵥ x)).re = qf ((((1 / 4 : ℝ)) : ℂ) • (1 +
          (((if α = 0 then 1 else -1 : ℝ)) : ℂ) • EB +
          (((if β = 0 then 1 else -1 : ℝ)) : ℂ) • EC +
          ((((if α = 0 then 1 else -1 : ℝ) * (if β = 0 then 1 else -1 : ℝ)) : ℝ) : ℂ) • EBC)) x := by
      rw [hsg α, hsg β]
      unfold qf cip
      push_cast
      rfl
    rw [e, qf_smul, qf_add, qf_add, qf_add, qf_one, qf_smul, qf_smul, qf_smul] at h'
    nlinarith
  have h1 : ∀ x, 0 ≤ nsq x + qf EB x + qf EC x + qf EBC x := by
    intro x; have := hq 0 0 x; simpa using this
  have h2 : ∀ x, 0 ≤ nsq x + qf EB x - qf EC x - qf EBC x := by
    intro x; have := hq 0 1 x; simp at this; linarith
  have h3 : ∀ x, 0 ≤ nsq x - qf EB x + qf EC x - qf EBC x := by
    intro x; have := hq 1 0 x; simp at this; linarith
  have h4 : ∀ x, 0 ≤ nsq x - qf EB x - qf EC x + qf EBC x := by
    intro x; have := hq 1 1 x; simp at this; linarith
  -- the Hermitian operator `G`
  have hG : ((1 / 2 : ℂ) • (EB + EC + EBC - 1)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.conjTranspose_add, hB.eq, hC.eq, hBC.eq, Matrix.conjTranspose_one]
    congr 1
    simp
  have hnorm' : ∀ l : ℕ, opNorm (EB * EBC ^ l * EC) ≤ γ := hnorm
  by_cases hι : IsEmpty ι
  · have : opNormInf (DecCosetMoE.posPart ((1 / 2 : ℂ) • (EB + EC + EBC - 1))) ≤ 0 := by
      apply opNorm_le_of _ _ le_rfl
      intro v hv
      exfalso
      unfold nsq at hv
      simp at hv
    have h0 := opNorm_nonneg (DecCosetMoE.posPart ((1 / 2 : ℂ) • (EB + EC + EBC - 1)))
    have : opNormInf (DecCosetMoE.posPart ((1 / 2 : ℂ) • (EB + EC + EBC - 1))) = 0 := le_antisymm this h0
    rw [this]; simpa using hγ
  rw [not_isEmpty_iff] at hι
  obtain ⟨j0, hj0⟩ := Finite.exists_max hG.eigenvalues
  have hpos := posPart_eq hG
  have hle : opNormInf (DecCosetMoE.posPart ((1 / 2 : ℂ) • (EB + EC + EBC - 1))) ≤
      max (hG.eigenvalues j0) 0 := by
    rw [hpos]
    apply opNorm_diag_le _ (star_mul_U hG) _ _ (le_max_right _ _)
    intro j
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (hj0 j) le_rfl
  have h0 := opNorm_nonneg (DecCosetMoE.posPart ((1 / 2 : ℂ) • (EB + EC + EBC - 1)))
  by_cases hg : hG.eigenvalues j0 ≤ 0
  · rw [max_eq_right hg] at hle
    have : opNormInf (DecCosetMoE.posPart ((1 / 2 : ℂ) • (EB + EC + EBC - 1))) = 0 := le_antisymm hle h0
    rw [this]; simpa using hγ
  push Not at hg
  rw [max_eq_left hg.le] at hle
  -- the top eigenvector
  have hψ1 := nsq_eigvec hG j0
  have hψ : (EB + EC + EBC - 1) *ᵥ (⇑(hG.eigenvectorBasis j0) : ι → ℂ) =
      ((2 * hG.eigenvalues j0 : ℝ) : ℂ) • (⇑(hG.eigenvectorBasis j0) : ι → ℂ) := by
    have h := hG.mulVec_eigenvectorBasis j0
    have h' : ((1 / 2 : ℂ) • (EB + EC + EBC - 1)) *ᵥ (⇑(hG.eigenvectorBasis j0) : ι → ℂ) =
        ((hG.eigenvalues j0 : ℝ) : ℂ) • (⇑(hG.eigenvectorBasis j0) : ι → ℂ) := by
      rw [h]; ext k; simp [Complex.real_smul]
    rw [Matrix.smul_mulVec] at h'
    have h'' := congrArg (fun v => (2 : ℂ) • v) h'
    simp only [smul_smul] at h''
    rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul] at h''
    rw [h'']
    congr 1
    push_cast
    ring
  have hmain := main_core EB EC EBC hB hC hBC h1 h2 h3 h4 γ hγ hnorm' (hG.eigenvalues j0) hg _ hψ1 hψ
  have : opNormInf (DecCosetMoE.posPart ((1 / 2 : ℂ) • (EB + EC + EBC - 1))) ^ 2 ≤ hG.eigenvalues j0 ^ 2 :=
    pow_le_pow_left₀ h0 hle 2
  linarith
