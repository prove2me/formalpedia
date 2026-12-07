-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.FixedUnit.cV_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:14:00.686484+00:00
-- url     : https://prove2.me/submissions/6fd4fa5a-0cce-4308-bb65-0f85201b7739

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_77.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarScalingByUnitStatement
import Definitions.hex_22.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteAdeleHaarScalingTotallyRealStatement
import Definitions.hex_17.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarScalingTensorUnitsStatement
import Definitions.hex_d9.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticePreservedCofinitelyByUnitStatement
import Definitions.hex_52.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLatticeMeasureEqOneStatement
import Definitions.hex_2b.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaIntegralRayLimit
import Theorems.hex_89.hex_b4.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_FixedUnit_cV_tmul
import Theorems.hex_fc.hex_f7.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_FixedUnit_cV_sigR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.FixedUnit
open GlobalTheory.CompanionTheory.SW.WBox (cK eW)
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.FixedUnit
theorem _root_.solution (σ : E →ₐ[F] E) (y : (AF F ⊗[F] E)ˣ) (n : (AF F)ˣ) (h : IsNm σ y n) (v : HeightOneSpectrum (𝓞 F)) :
    (n : AF F).2 v ⊗ₜ[F] (1 : E) = sigR (Fv F v) σ (cV v (y : AF F ⊗[F] E)) * cV v (y : AF F ⊗[F] E) := by
  have h1 := congrArg (cV (E := E) v) h
  rwa [map_mul, cV_tmul, cV_sigR] at h1
end GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.FixedUnit
