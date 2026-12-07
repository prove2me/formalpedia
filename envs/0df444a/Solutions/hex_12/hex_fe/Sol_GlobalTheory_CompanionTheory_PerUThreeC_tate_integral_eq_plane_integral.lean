-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUThreeC.tate_integral_eq_plane_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:47:28.784598+00:00
-- url     : https://prove2.me/submissions/b1f01a46-2daa-4eeb-a269-f5b87170b780

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_f9.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SliceMapTemperate
import Definitions.hex_3a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionQuotientComplex
import Definitions.hex_da.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionPeriodUnipotentThird
import Theorems.hex_16.hex_81.Thm_GlobalTheory_CompanionTheory_GodementFE_integral_mulC
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_CompanionTheory_TateC_integral_mulC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUThreeC
namespace GlobalTheory.CompanionTheory.PerUThreeC
theorem _root_.solution (R : ℂ → ℂ) (n : ℤ) (s : ℂ) :
    z1 R n s = ∫ w : ℂ, ph n w * ((‖w‖ ^ 2 : ℝ) : ℂ) ^ (s - 1) * R w := by
  have h1 : z1 R n s = ∫ a : ℂˣ, (fun z : ℂ => R z * (ph n z * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ s)) a ∂mulC := rfl
  rw [h1, integral_mulC (fun z : ℂ => R z * (ph n z * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ s))]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with w hw
  have hw0 : w ≠ 0 := hw
  have hB0 : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : 0 < ‖w‖ := norm_pos_iff.2 hw0
    exact_mod_cast (pow_pos this 2).ne'
  rw [Complex.cpow_sub _ _ hB0, Complex.cpow_one]
  push_cast
  push_cast at hB0
  field_simp
end GlobalTheory.CompanionTheory.PerUThreeC
