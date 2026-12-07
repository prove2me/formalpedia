-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualHolo.integrable_gI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:22:06.501276+00:00
-- url     : https://prove2.me/submissions/ef865457-1ff4-430d-8b2b-763ae1ad71a1

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_eb.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalfStatement
import Definitions.hex_34.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableModulusPowOnBoundedUnitsStatement
import Definitions.hex_e2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWhittakerIwasawaCoordinatesStatement
import Definitions.hex_cb.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDualRankinSelbergIntegrandStatement
import Definitions.hex_9b.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnZetaGL3GL2Dual
import Theorems.hex_55.hex_74.Thm_GlobalTheory_CompanionTheory_DualHolo_measurable_lI
import Theorems.hex_c8.hex_46.Thm_GlobalTheory_CompanionTheory_DualHolo_measurable_gI
import Theorems.hex_76.hex_2e.Thm_GlobalTheory_CompanionTheory_DualHolo_ae_mem_maximal_compact
import Theorems.hex_93.hex_f6.Thm_GlobalTheory_CompanionTheory_DualHolo_bound_gI
import Theorems.hex_2e.hex_35.Thm_GlobalTheory_T_integrable_modulus_pow_on_bounded_units
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualHolo
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.DualHolo
theorem _root_.solution (ψ : AddChar F Circle) {W : GL (Fin 3) F → ℂ} {W' : GL (Fin 2) F → ℂ}
    (h3 : TemperedBoundGL3 W) (h2 : TemperedBoundGL2 W') (σ : ℝ) (hσ : 0 < σ) :
    Integrable (fun p => ‖gI W W' p‖ * Real.exp (σ * lI p)) (GL2LocalData.mIw ψ) := by
  haveI hμ : (Ad3.LFS.hG ψ).IsHaarMeasure := by unfold Ad3.LFS.hG; infer_instance
  have hKc := GLnLocal.isCompact_integralGL F 2
  haveI : IsFiniteMeasure ((Ad3.LFS.hG ψ).restrict (GL2LocalData.K2 F)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  set ε : ℝ := min (1 / 4) (σ / 4) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hε2 : ε ≤ σ / 4 := min_le_right _ _
  obtain ⟨C₃, B₃, hb₃⟩ := h3.2 ε hε0 hε1
  obtain ⟨C₂, B₂, hb₂⟩ := h2.2 ε hε0 hε1
  have hi₁ := GlobalTheory.T.integrable_modulus_pow_on_bounded_units F (σ - 2 * ε) B₃ (by linarith)
  have hi₂ := GlobalTheory.T.integrable_modulus_pow_on_bounded_units F (2 * σ - ε) B₃ (by linarith)
  have hi₃ : Integrable (fun _ : GL (Fin 2) F => (1 : ℝ)) ((Ad3.LFS.hG ψ).restrict (GL2LocalData.K2 F)) :=
    integrable_const _
  have hprod := (hi₁.mul_prod (hi₂.mul_prod hi₃)).const_mul (max C₃ 0 * max C₂ 0)
  have hmeas : AEStronglyMeasurable (fun p => ‖gI W W' p‖ * Real.exp (σ * lI p)) (GL2LocalData.mIw ψ) :=
    ((measurable_gI h3 h2).norm.mul
      (Real.measurable_exp.comp (measurable_lI.const_mul σ))).aestronglyMeasurable
  refine Integrable.mono' hprod hmeas ?_
  filter_upwards [ae_mem_maximal_compact ψ] with p hp
  rw [Real.norm_of_nonneg (by positivity)]
  exact bound_gI hb₃ (fun x y k hk => (hb₂ x y k hk).1) p hp
end GlobalTheory.CompanionTheory.DualHolo
