-- Prove2me | Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompNonsplitPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompNonsplitPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:56:03.332604+00:00
-- url     : https://prove2.me/theorems/a61e2d65-f2b9-5f00-9093-0bfafcaf2980
-- title:
--   Iwasawa Decomp Nonsplit Place
-- statement:
--   Definitions and structural lemmas for Iwasawa Decomp Nonsplit Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompNonsplitPlace.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_24.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerAddConjEqOneUnramifiedCm
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedFiniteMapsRestriction
import Definitions.hex_26.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewScalarSelfDualAtPlaceStatement
import Definitions.hex_b7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEmbeddingRangeCharacterizationStatement
import Definitions.hex_8a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerPreservesAdelicLatticeStatement
import Definitions.hex_fe.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryStabilizerIsotropicDecompositionStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
namespace GlobalTheory.IwLineInert
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.IwLineInert
namespace GlobalTheory.IwLineInert
end GlobalTheory.IwLineInert


