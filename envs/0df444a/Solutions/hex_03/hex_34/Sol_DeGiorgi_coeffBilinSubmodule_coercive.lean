-- Prove2me | solution 1 for DeGiorgi.coeffBilinSubmodule_coercive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:00:45.878396+00:00
-- url     : https://prove2.me/submissions/c8b5b769-82d7-4233-9dc6-fab6359ffb9e

import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (A : EllipticCoeff d Ω)
    (H : Submodule ℝ (MeasureTheory.Lp E 2 (volume.restrict Ω))) :
    IsCoercive (coeffBilinSubmodule A H) := by
  refine ⟨A.lam, A.hlam, ?_⟩
  intro g
  let G : MeasureTheory.Lp E 2 (volume.restrict Ω) := H.subtypeL g
  let hAG_mem : MemLp (fun x => matMulE (A.a x) (G x)) 2 (volume.restrict Ω) :=
    coeffAction_memLp A (Lp.memLp G)
  have hcoeff_ae :
      coeffMulLpL A G =ᵐ[volume.restrict Ω] fun x => matMulE (A.a x) (G x) :=
    MemLp.coeFn_toLp hAG_mem
  have hright_int0 :
      Integrable (fun x => ⟪coeffMulLpL A G x, G x⟫_ℝ) (volume.restrict Ω) :=
    MeasureTheory.L2.integrable_inner (coeffMulLpL A G) G
  have hright_int :
      Integrable (fun x => ⟪matMulE (A.a x) (G x), G x⟫_ℝ) (volume.restrict Ω) := by
    refine hright_int0.congr ?_
    filter_upwards [hcoeff_ae] with x hx
    simp [hx]
  have hleft_int :
      Integrable (fun x => A.lam * ⟪G x, G x⟫_ℝ) (volume.restrict Ω) := by
    simpa using (MeasureTheory.L2.integrable_inner G G).const_mul A.lam
  have hcoer_ae :
      ∀ᵐ x ∂(volume.restrict Ω),
        A.lam * ⟪G x, G x⟫_ℝ ≤ ⟪matMulE (A.a x) (G x), G x⟫_ℝ := by
    filter_upwards [A.coercive] with x hx
    simpa [real_inner_comm, real_inner_self_eq_norm_sq] using hx (G x)
  have hmono :
      ∫ x, A.lam * ⟪G x, G x⟫_ℝ ∂(volume.restrict Ω) ≤
        ∫ x, ⟪matMulE (A.a x) (G x), G x⟫_ℝ ∂(volume.restrict Ω) :=
    integral_mono_ae hleft_int hright_int hcoer_ae
  have hright_eq :
      ∫ x, ⟪matMulE (A.a x) (G x), G x⟫_ℝ ∂(volume.restrict Ω) =
        coeffBilinSubmodule A H g g := by
    change ∫ x, ⟪matMulE (A.a x) (G x), G x⟫_ℝ ∂(volume.restrict Ω) =
      ⟪coeffMulLpL A G, G⟫_ℝ
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hcoeff_ae] with x hx
    simp [hx]
  calc
    A.lam * ‖g‖ * ‖g‖ = A.lam * ‖G‖ * ‖G‖ := by simp [G]
    _ = A.lam * ⟪G, G⟫_ℝ := by
          have hinner : ⟪G, G⟫_ℝ = ‖G‖ * ‖G‖ := by
            simp [pow_two]
          rw [hinner]
          ring
    _ = ∫ x, A.lam * ⟪G x, G x⟫_ℝ ∂(volume.restrict Ω) := by
          rw [MeasureTheory.L2.inner_def, integral_const_mul]
    _ ≤ ∫ x, ⟪matMulE (A.a x) (G x), G x⟫_ℝ ∂(volume.restrict Ω) := hmono
    _ = coeffBilinSubmodule A H g g := hright_eq
end DeGiorgi
