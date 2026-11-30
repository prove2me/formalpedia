-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxd2.hasDerivAt_rm_theta
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T13:55:14.660929+00:00
-- url     : https://prove2.me/submissions/a59820a0-37c6-41ef-a216-0e8c9bb61052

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

theorem solution (lam : Fin n → ℤ) (hD : AtDer) (hlam : Antitone lam) (X : Mat n) :
    HasDerivAt (fun t : ℝ => Rm lam ((1 + t • X)⁻¹)ᴴ) (∑ a, ∑ b, (-Xᴴ) a b • At lam a b) 0 := by
  have hR := PositivityTheory.RgBcC.rmLaws n lam
  have hGL : GLs n ∈ nhds (1 : Mat n) :=
    (isOpen_ne_fun (cd_det_aux (m := Fin n)).continuous continuous_const).mem_nhds (by simp)
  have hd : DifferentiableAt ℝ (Rm lam) 1 := (hR.2.2.contDiffAt hGL).differentiableAt (by simp)
  obtain ⟨L, hL, hLY⟩ := inv_deriv_aux (n := n)
  have hline : HasDerivAt (fun t : ℝ => (1 : Mat n) + t • X) X 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add (1 : Mat n)
    simp only [id, one_smul] at h
    exact h
  have h1 : HasDerivAt (fun t : ℝ => ((1 : Mat n) + t • X)⁻¹) (L X) 0 :=
    hL.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hline (by simp)
  let ct : Mat n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap
    { toFun := fun x => xᴴ
      map_add' := fun x y => Matrix.conjTranspose_add x y
      map_smul' := fun c x => by ext i j; simp [Matrix.conjTranspose_apply] }
  have h2 : HasDerivAt (fun t : ℝ => (((1 : Mat n) + t • X)⁻¹)ᴴ) (ct (L X)) 0 :=
    ct.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) h2 (by simp)
  have e : (fderiv ℝ (Rm lam) 1) (ct (L X)) = ∑ a, ∑ b, (-Xᴴ) a b • At lam a b := by
    have : ct (L X) = -Xᴴ := by
      show (L X)ᴴ = -Xᴴ
      rw [hLY, Matrix.conjTranspose_neg]
    rw [this]
    exact hD n lam hlam (-Xᴴ)
  exact h3.congr_deriv e

