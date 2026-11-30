-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxe.fr0Laws_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T12:25:43.259949+00:00
-- url     : https://prove2.me/submissions/a2d7d1b6-57d5-470b-b9da-3c5c2aca708b

import Definitions.hex_72.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffOnMatrixIff
import Definitions.hex_1c.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff Kronecker
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxe
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {n : ℕ}
section AuxCD
variable {m : Type} [Fintype m] [DecidableEq m]


theorem cd_entry_aux (i j : m) : ContDiff ℝ ∞ (fun x : Matrix m m ℂ => x i j) := by
  have h1 : ContDiff ℝ ∞ (fun x : Matrix m m ℂ => x i) := contDiff_apply ℝ (m → ℂ) i
  exact (contDiff_apply ℝ ℂ j).comp h1

theorem cd_det_aux : ContDiff ℝ ∞ (fun x : Matrix m m ℂ => x.det) := by
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun σ _ => ?_
  have : ContDiff ℝ ∞ (fun x : Matrix m m ℂ => ∏ i, x (σ i) i) :=
    contDiff_prod fun i _ => cd_entry_aux _ _
  simpa [Units.smul_def] using this.const_smul ((Equiv.Perm.sign σ : ℤ) : ℂ)

theorem cd_adj_aux : ContDiff ℝ ∞ (fun x : Matrix m m ℂ => x.adjugate) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  simp only [Matrix.adjugate_apply]
  refine cd_det_aux.comp ?_
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  by_cases ha : a = j
  · subst ha; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne ha]; exact cd_entry_aux a b

theorem cd_inv_aux : ContDiffOn ℝ ∞ (fun x : Matrix m m ℂ => x⁻¹) {x | x.det ≠ 0} := by
  have h : ∀ x : Matrix m m ℂ, x⁻¹ = (x.det)⁻¹ • x.adjugate := by
    intro x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  simp only [h]
  have h1 : ContDiffOn ℝ ∞ (fun x : Matrix m m ℂ => (x.det)⁻¹) {x | x.det ≠ 0} :=
    (cd_det_aux (m := m)).contDiffOn.inv fun x hx => hx
  exact ContDiffOn.smul (𝕜 := ℝ) (𝕜' := ℂ) h1 (cd_adj_aux (m := m)).contDiffOn

end AuxCD

theorem rhoW_cd_aux (hR : RmLaws) {n : ℕ} (lam : Fin n → ℤ) : ContDiffOn ℝ ∞ (rhoW lam) (GLs n) := by
  obtain ⟨h1, hmul, hcd⟩ := hR n lam
  have hRinv : ∀ x : Mat n, IsUnit x.det → Rm lam x * Rm lam x⁻¹ = 1 := by
    intro x hx
    have hx' : IsUnit (x⁻¹).det := by rw [Matrix.det_nonsing_inv]; exact hx.ringInverse
    rw [← hmul x x⁻¹ hx hx', Matrix.mul_nonsing_inv x hx, h1]
  have hdet : ∀ x ∈ GLs n, (Rm lam x).det ≠ 0 := by
    intro x hx h0
    have hx' : IsUnit x.det := isUnit_iff_ne_zero.2 hx
    have := congrArg Matrix.det (hRinv x hx')
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hA : ContDiffOn ℝ ∞ (fun x : Mat n => (Rm lam x)⁻¹) (GLs n) :=
    cd_inv_aux.comp hcd fun x hx => hdet x hx
  have hct : ContDiff ℝ ∞ (fun x : Mat n => xᴴ) := by
    let f : Mat n →ₗ[ℝ] Mat n :=
      { toFun := fun x => xᴴ
        map_add' := fun x y => Matrix.conjTranspose_add x y
        map_smul' := fun c x => by ext i j; simp [Matrix.conjTranspose_apply] }
    exact (LinearMap.toContinuousLinearMap f).contDiff
  have hB : ContDiffOn ℝ ∞ (fun x : Mat n => Rm lam xᴴ) (GLs n) := by
    refine hcd.comp hct.contDiffOn fun x hx => ?_
    show (xᴴ).det ≠ 0
    rw [Matrix.det_conjTranspose]
    exact fun h => hx (star_eq_zero.1 h)
  refine contDiffOn_pi.2 fun p => contDiffOn_pi.2 fun q => ?_
  have e : (fun x : Mat n => rhoW lam x p q) =
      fun x => (Rm lam x)⁻¹ q.1 p.1 * Rm lam xᴴ q.2 p.2 := by
    funext x; simp [rhoW, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  rw [e]
  exact ((cd_entry_aux q.1 p.1).comp_contDiffOn hA).mul ((cd_entry_aux q.2 p.2).comp_contDiffOn hB)

theorem swapL_aux {n : ℕ} (lam : Fin n → ℤ) (M : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ) (i j) :
    (swapJ lam * M) i j = M (i.2, i.1) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i.2, i.1)]
  · simp [swapJ]
  · intro b _ hb
    have : ¬ (i.1 = b.2 ∧ i.2 = b.1) := fun h => hb (Prod.ext h.2.symm h.1.symm)
    simp [swapJ, this]
  · simp

theorem swapR_aux {n : ℕ} (lam : Fin n → ℤ) (M : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ) (i j) :
    (M * swapJ lam) i j = M i (j.2, j.1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j.2, j.1)]
  · simp [swapJ]
  · intro b _ hb
    have : ¬ (b.1 = j.2 ∧ b.2 = j.1) := fun h => hb (Prod.ext h.1 h.2)
    simp [swapJ, this]
  · simp

theorem swap_kron_aux {n : ℕ} (lam : Fin n → ℤ) (A B : Matrix (Jd n lam) (Jd n lam) ℂ) :
    swapJ lam * (A ⊗ₖ B) = (B ⊗ₖ A) * swapJ lam := by
  ext i j
  rw [swapL_aux, swapR_aux]
  simp [Matrix.kroneckerMap_apply, mul_comm]

theorem swap_sq_aux {n : ℕ} (lam : Fin n → ℤ) : swapJ lam * swapJ lam = 1 := by
  ext i j
  rw [swapL_aux]
  simp only [swapJ, Matrix.one_apply, Prod.ext_iff]
  by_cases h : i.1 = j.1 ∧ i.2 = j.2 <;> simp [h] <;> tauto

theorem rm_inv_aux (hR : RmLaws) {n : ℕ} (lam : Fin n → ℤ) (y : Mat n) (hy : IsUnit y.det) :
    Rm lam y⁻¹ = (Rm lam y)⁻¹ := by
  obtain ⟨h1, hmul, -⟩ := hR n lam
  have hy' : IsUnit (y⁻¹).det := by rw [Matrix.det_nonsing_inv]; exact hy.ringInverse
  have : Rm lam y * Rm lam y⁻¹ = 1 := by
    rw [← hmul y y⁻¹ hy hy', Matrix.mul_nonsing_inv y hy, h1]
  exact (Matrix.inv_eq_right_inv this).symm

theorem rm_unit_aux (hR : RmLaws) {n : ℕ} (lam : Fin n → ℤ) (y : Mat n) (hy : IsUnit y.det) :
    IsUnit (Rm lam y).det := by
  obtain ⟨h1, hmul, -⟩ := hR n lam
  have hy' : IsUnit (y⁻¹).det := by rw [Matrix.det_nonsing_inv]; exact hy.ringInverse
  have : Rm lam y * Rm lam y⁻¹ = 1 := by
    rw [← hmul y y⁻¹ hy hy', Matrix.mul_nonsing_inv y hy, h1]
  exact Matrix.isUnit_det_of_right_inverse this

theorem conj_id_aux (hR : RmLaws) {n : ℕ} (lam : Fin n → ℤ) (x : Mat n) (hx : IsUnit x.det) :
    swapJ lam * rhoW lam (xᴴ)⁻¹ = rhoW lam x * swapJ lam := by
  have hxh : IsUnit (xᴴ).det := by rw [Matrix.det_conjTranspose]; exact hx.star
  have e1 : (Rm lam (xᴴ)⁻¹)⁻¹ = Rm lam xᴴ := by
    rw [rm_inv_aux hR lam _ hxh, Matrix.nonsing_inv_nonsing_inv _ (rm_unit_aux hR lam _ hxh)]
  have e2 : ((xᴴ)⁻¹)ᴴ = x⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose]
  have e : rhoW lam (xᴴ)⁻¹ = (Rm lam xᴴ)ᵀ ⊗ₖ ((Rm lam x)⁻¹)ᵀ := by
    unfold rhoW; rw [e1, e2, rm_inv_aux hR lam _ hx]
  rw [e, swap_kron_aux]
  rfl

theorem inv_deriv_aux {n : ℕ} :
    ∃ L : Mat n →L[ℝ] Mat n, HasFDerivAt (fun x : Mat n => x⁻¹) L 1 ∧ ∀ Y, L Y = -Y := by
  have hdet1 : {x : Mat n | x.det ≠ 0} ∈ nhds (1 : Mat n) :=
    (isOpen_ne_fun (cd_det_aux (m := Fin n)).continuous continuous_const).mem_nhds (by simp)
  have hinv : DifferentiableAt ℝ (fun x : Mat n => x⁻¹) 1 :=
    ((cd_inv_aux (m := Fin n)).contDiffAt hdet1).differentiableAt (by simp)
  set L := fderiv ℝ (fun x : Mat n => x⁻¹) 1
  refine ⟨L, hinv.hasFDerivAt, fun Y => ?_⟩
  let m2 : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] Mat n :=
    LinearMap.mk₂ ℝ (fun a b => a * b) (fun a a' b => Matrix.add_mul a a' b)
      (fun c a b => Matrix.smul_mul c a b) (fun a b b' => Matrix.mul_add a b b')
      (fun c a b => Matrix.mul_smul a c b)
  let B : Mat n →L[ℝ] Mat n →L[ℝ] Mat n :=
    LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap :
      (Mat n →ₗ[ℝ] Mat n) ≃ₗ[ℝ] (Mat n →L[ℝ] Mat n)).toLinearMap ∘ₗ m2)
  have hB : ∀ a b, B a b = a * b := fun a b => rfl
  have hD := B.hasFDerivAt_of_bilinear (hasFDerivAt_id (𝕜 := ℝ) (1 : Mat n)) hinv.hasFDerivAt
  have hconst : (fun y : Mat n => B (id y) (y⁻¹)) =ᶠ[nhds 1] fun _ => (1 : Mat n) := by
    filter_upwards [hdet1] with y hy
    rw [hB]; exact Matrix.mul_nonsing_inv y (isUnit_iff_ne_zero.2 hy)
  have h0 := hD.unique ((hasFDerivAt_const (1 : Mat n) (1 : Mat n)).congr_of_eventuallyEq hconst)
  have := congrArg (fun T : Mat n →L[ℝ] Mat n => T Y) h0
  have e : B 1 (L Y) + B Y (1 : Mat n)⁻¹ = 0 := this
  rw [hB, hB, inv_one, Matrix.one_mul, Matrix.mul_one] at e
  exact eq_neg_of_add_eq_zero_left e

theorem rhoW_mul_aux (hR : RmLaws) {n : ℕ} (lam : Fin n → ℤ) (x y : Mat n) (hx : IsUnit x.det)
    (hy : IsUnit y.det) : rhoW lam (x * y) = rhoW lam x * rhoW lam y := by
  obtain ⟨-, hRm, -⟩ := hR n lam
  have hxh : IsUnit (xᴴ).det := by rw [Matrix.det_conjTranspose]; exact hx.star
  have hyh : IsUnit (yᴴ).det := by rw [Matrix.det_conjTranspose]; exact hy.star
  unfold rhoW
  rw [hRm x y hx hy, Matrix.mul_inv_rev, Matrix.transpose_mul, Matrix.conjTranspose_mul, hRm _ _ hyh hxh,
    Matrix.transpose_mul, ← Matrix.mul_kronecker_mul]

theorem cd_quad_aux {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    ContDiff ℝ ∞ (fun y : Matrix m m ℂ => y * A * yᴴ) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine ContDiff.sum fun l _ => ContDiff.mul (ContDiff.sum fun k _ => ?_) ?_
  · exact (cd_entry_aux i k).mul contDiff_const
  · have : ContDiff ℝ ∞ (fun y : Matrix m m ℂ => Complex.conjCLE (y j l)) :=
      Complex.conjCLE.contDiff.comp (cd_entry_aux j l)
    exact this
theorem solution (hR : RmLaws) (hG : GamMul) (hM : MtLaws) (hD : GamDer) : MatrixFrechetDerivativeAtZeroLaws := by
  intro n lam
  obtain ⟨hR1, -, -⟩ := hR n lam
  obtain ⟨hM1, hMm, -, -⟩ := hM n
  obtain ⟨hG1, hGm⟩ := hG n
  refine ⟨?_, ?_, ?_⟩
  · have hr : rhoW lam (1 : Mat n) = 1 := by
      unfold rhoW
      rw [hR1, Matrix.conjTranspose_one, hR1, inv_one, Matrix.transpose_one, Matrix.one_kronecker_one]
    unfold fr0
    rw [inv_one, hM1, Matrix.transpose_one, hG1, hr, Matrix.one_kronecker_one]
  · intro x y hx hy
    unfold fr0
    rw [Matrix.mul_inv_rev, hMm, Matrix.transpose_mul, hGm, rhoW_mul_aux hR lam x y hx hy,
      ← Matrix.mul_kronecker_mul]
  · have hρ := rhoW_cd_aux hR lam
    have hgam : ContDiff ℝ ∞ (gamM (n := n)) := (hD n).1.restrict_scalars ℝ
    let cfL : Mat n →L[ℝ] (Md n → ℂ) := LinearMap.toContinuousLinearMap (cf n)
    have hMt : ContDiff ℝ ∞ (fun y : Mat n => Mt y) := by
      refine contDiff_pi.2 fun p => contDiff_pi.2 fun q => ?_
      have := (contDiff_apply ℝ ℂ p).comp (cfL.contDiff.comp (cd_quad_aux (hbM q)))
      exact this
    let tr : Matrix (Md n) (Md n) ℂ →L[ℝ] Matrix (Md n) (Md n) ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun x => xᵀ
        map_add' := fun x y => Matrix.transpose_add x y
        map_smul' := fun c x => Matrix.transpose_smul c x }
    have hGx : ContDiffOn ℝ ∞ (fun x : Mat n => gamM (Mt x⁻¹)ᵀ) (GLs n) := by
      have := (hgam.comp (tr.contDiff.comp hMt)).comp_contDiffOn (cd_inv_aux (m := Fin n))
      exact this
    refine contDiffOn_pi.2 fun p => contDiffOn_pi.2 fun q => ?_
    have e : (fun x : Mat n => fr0 lam x p q) =
        fun x => gamM (Mt x⁻¹)ᵀ p.1 q.1 * rhoW lam x p.2 q.2 := by
      funext x; simp [fr0, Matrix.kroneckerMap_apply]
    rw [e]
    exact ((cd_entry_aux p.1 q.1).comp_contDiffOn hGx).mul ((cd_entry_aux p.2 q.2).comp_contDiffOn hρ)

