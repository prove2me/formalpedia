-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HAbsC.ph_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:49:50.036854+00:00
-- url     : https://prove2.me/submissions/f6dca2e0-987e-4b53-9230-7887ab4516ef

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_9a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteHIntegralComplex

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HAbsC
namespace GlobalTheory.CompanionTheory.HAbsC
theorem _root_.solution (k : ℕ) {c : ℂ} (hc : c ≠ 0) :
    ph (2 * (k : ℤ) - 2) (c ^ 2) * ph (4 * (k : ℤ) - 4) c⁻¹ = 1 := by
  have hn : ((‖c‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
  set u : ℂ := c / ((‖c‖ : ℝ) : ℂ) with hu
  have hu0 : u ≠ 0 := div_ne_zero hc hn
  have h1 : c ^ 2 / ((‖c ^ 2‖ : ℝ) : ℂ) = u ^ 2 := by
    rw [norm_pow, hu, div_pow]
    push_cast
    rfl
  have h2 : c⁻¹ / ((‖c⁻¹‖ : ℝ) : ℂ) = u⁻¹ := by
    rw [norm_inv, hu, inv_div]
    push_cast
    field_simp
  unfold ph
  rw [h1, h2, ← zpow_natCast u 2, ← _root_.zpow_mul, _root_.inv_zpow', ← zpow_add₀ hu0]
  have : ((2 : ℕ) : ℤ) * (2 * (k : ℤ) - 2) + -(4 * (k : ℤ) - 4) = 0 := by
    push_cast
    ring
  rw [this, zpow_zero]
end GlobalTheory.CompanionTheory.HAbsC
