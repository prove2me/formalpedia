-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxe.hasFDerivAt_inv_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T15:28:03.6594+00:00
-- url     : https://prove2.me/submissions/722de3d9-d662-49a5-bff7-8f4f2dd95e94

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_72.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffOnMatrixIff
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
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxe
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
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
theorem solution :
    HasFDerivAt (fun x : Matrix ι ι ℂ => x⁻¹) (-ContinuousLinearMap.id ℝ (Matrix ι ι ℂ)) 1 := by
  have hdet1 : {x : Matrix ι ι ℂ | x.det ≠ 0} ∈ nhds (1 : Matrix ι ι ℂ) :=
    (isOpen_ne_fun (cd_det_aux (m := ι)).continuous continuous_const).mem_nhds (by simp)
  have hinv : DifferentiableAt ℝ (fun x : Matrix ι ι ℂ => x⁻¹) 1 :=
    ((cd_inv_aux (m := ι)).contDiffAt hdet1).differentiableAt (by simp)
  set L := fderiv ℝ (fun x : Matrix ι ι ℂ => x⁻¹) 1
  have hLY : ∀ Y, L Y = -Y := by
    intro Y
    let m2 : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
      LinearMap.mk₂ ℝ (fun a b => a * b) (fun a a' b => Matrix.add_mul a a' b)
        (fun c a b => Matrix.smul_mul c a b) (fun a b b' => Matrix.mul_add a b b')
        (fun c a b => Matrix.mul_smul a c b)
    let B : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
      LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap :
        (Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ) ≃ₗ[ℝ] (Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ)).toLinearMap ∘ₗ m2)
    have hB : ∀ a b, B a b = a * b := fun a b => rfl
    have hD := B.hasFDerivAt_of_bilinear (hasFDerivAt_id (𝕜 := ℝ) (1 : Matrix ι ι ℂ)) hinv.hasFDerivAt
    have hconst : (fun y : Matrix ι ι ℂ => B (id y) (y⁻¹)) =ᶠ[nhds 1] fun _ => (1 : Matrix ι ι ℂ) := by
      filter_upwards [hdet1] with y hy
      rw [hB]; exact Matrix.mul_nonsing_inv y (isUnit_iff_ne_zero.2 hy)
    have h0 := hD.unique ((hasFDerivAt_const (1 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)).congr_of_eventuallyEq hconst)
    have := congrArg (fun T : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ => T Y) h0
    have e : B 1 (L Y) + B Y (1 : Matrix ι ι ℂ)⁻¹ = 0 := this
    rw [hB, hB, inv_one, Matrix.one_mul, Matrix.mul_one] at e
    exact eq_neg_of_add_eq_zero_left e
  have hL : L = -ContinuousLinearMap.id ℝ (Matrix ι ι ℂ) := by
    ext1 Y; rw [hLY]; rfl
  rw [← hL]; exact hinv.hasFDerivAt

