-- Prove2me | Definitions.hex_52.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigASchwartzEvalEqual
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigASchwartzEvalEqual
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:02:42.089622+00:00
-- url     : https://prove2.me/theorems/527e3088-3cd8-57d0-bccb-bd2dd6d048a7
-- title:
--   Config ASchwartz Eval Equal
-- statement:
--   Definitions and structural lemmas for Config ASchwartz Eval Equal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigASchwartzEvalEqual.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralBound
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
namespace GlobalTheory.ConeIdeleMeas
end GlobalTheory.ConeIdeleMeas
end


