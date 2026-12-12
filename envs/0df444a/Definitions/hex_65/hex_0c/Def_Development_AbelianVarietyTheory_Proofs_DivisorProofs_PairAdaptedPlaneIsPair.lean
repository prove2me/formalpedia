-- Prove2me | Definitions.hex_65.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneIsPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneIsPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:30:25.474355+00:00
-- url     : https://prove2.me/theorems/650cad71-626a-5348-b2a9-ea38832ea7be
-- title:
--   Pair Adapted Plane Is Pair
-- statement:
--   Definitions and structural lemmas for Pair Adapted Plane Is Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneIsPair.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_2c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFunctionalVanishingStatement
import Definitions.hex_4a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneRestrictionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.EvZeroKer
end GlobalTheory.EvZeroKer


