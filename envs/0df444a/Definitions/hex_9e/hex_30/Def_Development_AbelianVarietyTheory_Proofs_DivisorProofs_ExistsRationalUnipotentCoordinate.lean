-- Prove2me | Definitions.hex_9e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalUnipotentCoordinate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalUnipotentCoordinate
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:40:57.231488+00:00
-- url     : https://prove2.me/theorems/9e30ec0b-5efc-5de5-a1a3-990a6381276d
-- title:
--   Exists Rational Unipotent Coordinate
-- statement:
--   Definitions and structural lemmas for Exists Rational Unipotent Coordinate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalUnipotentCoordinate.lean

import Mathlib
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAutSub
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_bd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsHypPl
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.UnipDom
noncomputable section
namespace GlobalTheory.ThK.IntV.HypRatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
end GlobalTheory.ThK.IntV.HypRatPt
end


