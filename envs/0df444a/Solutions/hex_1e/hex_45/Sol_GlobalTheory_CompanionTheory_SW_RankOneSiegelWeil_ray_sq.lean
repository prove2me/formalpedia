-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.ray_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:50:33.60947+00:00
-- url     : https://prove2.me/submissions/85e701fb-2924-414c-bb8b-2aba10d37380

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_c4.hex_fe.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryGroupFiniteVolumeStatement
import Definitions.hex_af.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteCovolumeUnimodularStatement
import Definitions.hex_c7.hex_bf.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArithmeticUnitaryGroupDiscreteStatement
import Definitions.hex_a3.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleClassCompactRayDecompositionStatement
import Definitions.hex_a1.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTestFunctionBoundedLargeNormStatement
import Definitions.hex_4f.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaIntegralRayFormulaStatement
import Definitions.hex_3a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSeriesInvariantRationalUnitsStatement
import Definitions.hex_60.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaIntegralRayLimitStatement
import Definitions.hex_3a.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneSiegelWeilThetaAverageStatement
import Definitions.hex_eb.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryScalarHasNormOneStatement
import Definitions.hex_7b.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayNormAndModuleFormulaStatement
import Definitions.hex_2e.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionSideEquidistribution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
namespace GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
theorem _root_.solution {F : Type} [Field F] [NumberField F] {θ : ℝ →+* Ainf F} {r : ℝ → (AF F)ˣ} (hr : IsRay θ r) {ε : ℝ}
    (hε : 0 < ε) : r (ε ^ 2) = r ε * r ε := by
  apply Units.ext
  have h1 := hr ε hε
  have h2 := hr (ε ^ 2) (by positivity)
  refine Prod.ext ?_ ?_
  · change ((r (ε ^ 2) : AF F)).1 = (r ε : AF F).1 * (r ε : AF F).1
    rw [h1.1, h2.1, ← map_mul, sq]
  · change ((r (ε ^ 2) : AF F)).2 = (r ε : AF F).2 * (r ε : AF F).2
    rw [h1.2, h2.2, one_mul]
end GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
