-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxd2.rd_anti
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T13:57:23.842005+00:00
-- url     : https://prove2.me/submissions/9d434e6e-0dd9-458a-bf8b-1a2828369e36

import Definitions.hex_3a.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_HasDerivAtRmOne
import Definitions.hex_e8.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_HasDerivAtInvLine
import Theorems.hex_c9.hex_f0.Thm_PositivityTheory_RgBcC_rmLaws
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
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxd2
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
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

theorem left_gen_aux {n : ℕ} {J : Type} [Fintype J] [DecidableEq J] (φ : Mat n → Matrix J J ℂ)
    (D' : Mat n →L[ℝ] Matrix J J ℂ) (hD' : HasFDerivAt φ D' 1) (x : Mat n) (hx : x ∈ GLs n)
    (hmul : ∀ y ∈ GLs n, φ y = φ x * φ (x⁻¹ * y)) :
    HasFDerivAt φ
      ((LinearMap.toContinuousLinearMap
        ({ toFun := fun M => φ x * M, map_add' := fun M M' => Matrix.mul_add _ M M',
           map_smul' := fun c M => Matrix.mul_smul _ c M } : Matrix J J ℂ →ₗ[ℝ] Matrix J J ℂ)).comp
        (D'.comp (LinearMap.toContinuousLinearMap
          ({ toFun := fun y => x⁻¹ * y, map_add' := fun y y' => Matrix.mul_add _ y y',
             map_smul' := fun c y => Matrix.mul_smul _ c y } : Mat n →ₗ[ℝ] Mat n)))) x := by
  have hGo : IsOpen (GLs n) := isOpen_ne_fun (cd_det_aux (m := Fin n)).continuous continuous_const
  have hxu : IsUnit x.det := isUnit_iff_ne_zero.2 hx
  set lx : Mat n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap
    ({ toFun := fun y => x⁻¹ * y, map_add' := fun y y' => Matrix.mul_add _ y y',
       map_smul' := fun c y => Matrix.mul_smul _ c y } : Mat n →ₗ[ℝ] Mat n)
  set lm : Matrix J J ℂ →L[ℝ] Matrix J J ℂ := LinearMap.toContinuousLinearMap
    ({ toFun := fun M => φ x * M, map_add' := fun M M' => Matrix.mul_add _ M M',
       map_smul' := fun c M => Matrix.mul_smul _ c M } : Matrix J J ℂ →ₗ[ℝ] Matrix J J ℂ)
  have hd1' : HasFDerivAt φ D' (lx x) := by
    rw [show lx x = 1 from Matrix.nonsing_inv_mul x hxu]; exact hD'
  have hg : HasFDerivAt (fun y => lm (φ (lx y))) (lm.comp (D'.comp lx)) x :=
    lm.hasFDerivAt.comp x (hd1'.comp x lx.hasFDerivAt)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hGo.mem_nhds hx] with y hy
  exact hmul y hy

theorem solution (lam : Fin n → ℤ) (hD : AtDer) (hlam : Antitone lam) (N : Matrix (Jd n lam) (Jd n lam) ℂ)
    (i j : Jd n lam) {x : Mat n} (hx : x ∈ GLs n) (X : Mat n) :
    Rd X (fun y => (Rm lam (y⁻¹)ᴴ * N) i j) x = (Rm lam (x⁻¹)ᴴ * (∑ a, ∑ b, (-Xᴴ) a b • At lam a b) * N) i j := by
  have hR := PositivityTheory.RgBcC.rmLaws n lam
  have hGo : IsOpen (GLs n) := isOpen_ne_fun (cd_det_aux (m := Fin n)).continuous continuous_const
  have hxu : IsUnit x.det := isUnit_iff_ne_zero.2 hx
  have hd1 : DifferentiableAt ℝ (Rm lam) 1 :=
    (hR.2.2.contDiffAt (hGo.mem_nhds (by simp [GLs]))).differentiableAt (by simp)
  obtain ⟨L, hL, hLY⟩ := inv_deriv_aux (n := n)
  let ct : Mat n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap
    { toFun := fun x => xᴴ
      map_add' := fun x y => Matrix.conjTranspose_add x y
      map_smul' := fun c x => by ext i j; simp [Matrix.conjTranspose_apply] }
  have hct : ∀ y, ct y = yᴴ := fun y => rfl
  have hψ1 : HasFDerivAt (fun y : Mat n => Rm lam (y⁻¹)ᴴ) ((fderiv ℝ (Rm lam) 1).comp (ct.comp L)) 1 := by
    have h1 : HasFDerivAt (fun y : Mat n => (y⁻¹)ᴴ) (ct.comp L) 1 := ct.hasFDerivAt.comp 1 hL
    have h2 : HasFDerivAt (Rm lam) (fderiv ℝ (Rm lam) 1) (((1 : Mat n)⁻¹)ᴴ) := by
      rw [inv_one, Matrix.conjTranspose_one]; exact hd1.hasFDerivAt
    exact h2.comp 1 h1
  have hmul : ∀ y ∈ GLs n, Rm lam (y⁻¹)ᴴ = Rm lam (x⁻¹)ᴴ * Rm lam ((x⁻¹ * y)⁻¹)ᴴ := by
    intro y hy
    have hyu : IsUnit y.det := isUnit_iff_ne_zero.2 hy
    have hxy : IsUnit (x⁻¹ * y).det := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv]; exact hxu.ringInverse.mul hyu
    have hu1 : IsUnit ((x⁻¹)ᴴ).det := by
      rw [Matrix.det_conjTranspose, Matrix.det_nonsing_inv]; exact hxu.ringInverse.star
    have hu2 : IsUnit (((x⁻¹ * y)⁻¹)ᴴ).det := by
      rw [Matrix.det_conjTranspose, Matrix.det_nonsing_inv]; exact hxy.ringInverse.star
    rw [← hR.2.1 _ _ hu1 hu2, ← Matrix.conjTranspose_mul, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ hxu, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hxu, Matrix.mul_one]
  have hψ := left_gen_aux (fun y : Mat n => Rm lam (y⁻¹)ᴴ) _ hψ1 x hx hmul
  let E : Matrix (Jd n lam) (Jd n lam) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => (M * N) i j
      map_add' := fun M M' => by simp [Matrix.add_mul]
      map_smul' := fun r M => by simp [Matrix.smul_mul] }
  have hf := E.hasFDerivAt.comp x hψ
  unfold Rd
  refine (congrArg (fun T => T (x * X)) hf.fderiv).trans ?_
  show ((Rm lam (x⁻¹)ᴴ * (fderiv ℝ (Rm lam) 1) (ct (L (x⁻¹ * (x * X))))) * N) i j = _
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hxu, hLY, hct, Matrix.conjTranspose_neg]
  have e : (fderiv ℝ (Rm lam) 1) (-Xᴴ) = ∑ a, ∑ b, (-Xᴴ) a b • At lam a b := hD n lam hlam (-Xᴴ)
  rw [e]

