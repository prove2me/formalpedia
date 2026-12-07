-- Prove2me | Definitions.hex_7c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigASchwartzLocalEvalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigASchwartzLocalEvalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:06:01.203536+00:00
-- url     : https://prove2.me/theorems/7cb3f1ae-8039-5c88-8047-4601b98793a8
-- title:
--   Config ASchwartz Local Eval Statement
-- statement:
--   Definitions and structural lemmas for Config ASchwartz Local Eval Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigASchwartzLocalEvalStatement.lean

import Mathlib
import Definitions.hex_87.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigASchwartzLocalEval
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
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


