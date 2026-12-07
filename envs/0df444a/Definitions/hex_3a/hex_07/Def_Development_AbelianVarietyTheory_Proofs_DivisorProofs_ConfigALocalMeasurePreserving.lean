-- Prove2me | Definitions.hex_3a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalMeasurePreserving
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalMeasurePreserving
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:44:48.29221+00:00
-- url     : https://prove2.me/theorems/3a07ece1-0297-5b95-bfbf-f9b864a99481
-- title:
--   Config ALocal Measure Preserving
-- statement:
--   Definitions and structural lemmas for Config ALocal Measure Preserving, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalMeasurePreserving.lean

import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMatPair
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv GlobalTheory.ThK.LemF.QuotInv.StabCoord
noncomputable section
namespace GlobalTheory.ThK.LemF.QuotInv.StabCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThK.LemF.QuotInv.StabCoord
end


