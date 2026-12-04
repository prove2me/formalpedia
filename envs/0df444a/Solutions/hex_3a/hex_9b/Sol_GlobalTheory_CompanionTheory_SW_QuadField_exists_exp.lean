-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.QuadField.exists_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:26:22.475585+00:00
-- url     : https://prove2.me/submissions/8938be09-d4b3-429a-bc76-eae44955738d

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_82.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralUnramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.QuadField
variable {K : Type} [Field K] (w : Valuation K (WithZero (Multiplicative ℤ)))
namespace GlobalTheory.CompanionTheory.SW.QuadField
theorem _root_.solution {x : K} (hx : x ≠ 0) (h1 : w x ≤ 1) :
    ∃ k : ℕ, w x = WithZero.exp (-(k : ℤ)) := by
  have h0 : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  obtain ⟨a, ha⟩ : ∃ a : ℤ, w x = WithZero.exp a := ⟨WithZero.log (w x), (WithZero.exp_log h0).symm⟩
  rw [ha] at h1
  have ha0 : a ≤ 0 := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp] at h1
    exact h1
  refine ⟨(-a).toNat, ?_⟩
  rw [ha, Int.toNat_of_nonneg (by omega), neg_neg]
end GlobalTheory.CompanionTheory.SW.QuadField
