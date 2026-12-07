-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUThreeC.decay_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:49:47.010457+00:00
-- url     : https://prove2.me/submissions/86baeb6e-ce56-4868-a00c-a48ec226bf42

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
theorem _root_.solution {ρ e : ℝ} (hρ : 0 ≤ ρ) (he : 0 < e) {L : ℕ} (hL : 2 ≤ L) :
    ((1 + ρ * e) ^ L)⁻¹ ≤ max 1 (e ^ 2)⁻¹ * (1 + ρ ^ 2)⁻¹ := by
  set m := max 1 (e ^ 2)⁻¹ with hm
  have h1 : 1 ≤ m := le_max_left _ _
  have h2 : 1 ≤ m * e ^ 2 := by
    have : (e ^ 2)⁻¹ ≤ m := le_max_right _ _
    have he2 : 0 < e ^ 2 := by positivity
    calc (1 : ℝ) = (e ^ 2)⁻¹ * e ^ 2 := by field_simp
      _ ≤ m * e ^ 2 := by gcongr
  have hb : 1 ≤ 1 + ρ * e := by nlinarith [mul_nonneg hρ he.le]
  have h3 : (1 + ρ * e) ^ 2 ≤ (1 + ρ * e) ^ L := pow_le_pow_right₀ hb hL
  have hp : 0 < 1 + ρ ^ 2 := by positivity
  have h4 : 1 + ρ ^ 2 ≤ m * (1 + ρ * e) ^ 2 := by
    have a1 : 0 ≤ ρ * e := by positivity
    have a2 : ρ ^ 2 ≤ m * e ^ 2 * ρ ^ 2 := by nlinarith [sq_nonneg ρ]
    nlinarith
  rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div]
  rw [div_le_iff₀ (by linarith)]
  nlinarith
end GlobalTheory.CompanionTheory.PerUThreeC
