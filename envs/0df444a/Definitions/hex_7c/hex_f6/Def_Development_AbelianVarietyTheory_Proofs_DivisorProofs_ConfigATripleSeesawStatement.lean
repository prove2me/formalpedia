-- Prove2me | Definitions.hex_7c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleSeesawStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleSeesawStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:25:30.375053+00:00
-- url     : https://prove2.me/theorems/7cf6a164-52dd-5ac0-afa2-f7b06fd405f4
-- title:
--   Config ATriple Seesaw Statement
-- statement:
--   Definitions and structural lemmas for Config ATriple Seesaw Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleSeesawStatement.lean

import Mathlib
import Definitions.hex_b3.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleSeesaw
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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


