-- Prove2me | Definitions.hex_e1.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalTriplePlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalTriplePlace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T11:45:57.993034+00:00
-- url     : https://prove2.me/theorems/e1262c17-d022-558a-a343-b4d5041e78d3
-- title:
--   Config ALocal Triple Place
-- statement:
--   Definitions and structural lemmas for Config ALocal Triple Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalTriplePlace.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_57.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfTensEqOfNeZero
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_de.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairEigenUnique
import Definitions.hex_28.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceFirstOfHyp
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMovesYByIotaAndX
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
noncomputable section
open scoped Classical
namespace GlobalTheory.ThK.ShiftUnip
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThK.ShiftUnip


