-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Dense.mul_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:35:42.334262+00:00
-- url     : https://prove2.me/submissions/9bd00258-3c2a-4c9f-910c-42493c090990

import Mathlib
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_99.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExtensionEmbeddingEvInfRealAd
import Definitions.hex_98.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfPiInf
import Definitions.hex_9e.hex_87.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExistsAdelePiInf
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.Dbl.Dense
theorem _root_.solution (c : AF F) (v : mixedEmbedding.mixedSpace F) : c * lift v = lift (evI F c * v) := by
  refine Prod.ext ?_ (mul_zero _)
  show c.1 * (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm v =
    (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (evI F c * v)
  rw [map_mul]
  exact congrArg (· * _) (RingEquiv.symm_apply_apply _ _).symm
end GlobalTheory.ThK.Dbl.Dense
