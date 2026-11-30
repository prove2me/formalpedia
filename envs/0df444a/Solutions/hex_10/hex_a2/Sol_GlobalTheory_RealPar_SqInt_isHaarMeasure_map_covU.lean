-- Prove2me | solution 1 for GlobalTheory.RealPar.SqInt.isHaarMeasure_map_covU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:59:03.012991+00:00
-- url     : https://prove2.me/submissions/00bcec59-cc89-4dcd-9726-e298e7420132

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Theorems.hex_92.hex_50.Thm_GlobalTheory_RealPar_SqInt_continuous_covU
import Theorems.hex_c8.hex_8a.Thm_GlobalTheory_RealPar_SqInt_surjective_covU
import Theorems.hex_a2.hex_3f.Thm_GlobalTheory_RealPar_SqInt_isProperMap_covU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.RealPar Matrix MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.SqInt
variable {p q n : ℕ}
namespace GlobalTheory.RealPar.SqInt
theorem _root_.solution {e : Ix p q ≃ Fin n} {ε : Fin n → Bool} (h : BlockOrd e ε) (T : GrpData p q) :
    (T.haar.map (covU h T)).IsHaarMeasure :=
  Measure.isHaarMeasure_map T.haar (covU h T) (continuous_covU h T) (surjective_covU h T)
    (isProperMap_iff_tendsto_cocompact.1 (isProperMap_covU h T)).2
end GlobalTheory.RealPar.SqInt
