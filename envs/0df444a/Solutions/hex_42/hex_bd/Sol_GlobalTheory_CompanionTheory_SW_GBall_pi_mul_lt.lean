-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.GBall.pi_mul_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:32:36.640685+00:00
-- url     : https://prove2.me/submissions/65267ab7-b7e3-4dec-8068-0fd5965f808d

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_16.hex_2f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOneStatement
import Definitions.hex_d5.hex_a4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardLocalHaarPropertiesStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.GBall
variable {F : Type} [Field F] [NumberField F]
variable {v : HeightOneSpectrum (𝓞 F)} {ι : Type} [Fintype ι]
namespace GlobalTheory.CompanionTheory.SW.GBall
theorem _root_.solution {π : Fv F v} (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) {a : Fv F v}
    (h1 : Valued.v a ≤ 1) : Valued.v (π * a) < 1 := by
  rw [map_mul, hπ]
  calc WithZero.exp (-1 : ℤ) * Valued.v a ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul_of_nonneg_left h1 zero_le
    _ < 1 := by
      rw [mul_one]
      exact (WithZero.exp_lt_exp.mpr (by norm_num : (-1 : ℤ) < 0)).trans_eq WithZero.exp_zero
end GlobalTheory.CompanionTheory.SW.GBall
