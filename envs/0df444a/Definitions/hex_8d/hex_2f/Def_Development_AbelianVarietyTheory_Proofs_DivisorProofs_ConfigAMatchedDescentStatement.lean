-- Prove2me | Definitions.hex_8d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAMatchedDescentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAMatchedDescentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:34:10.629308+00:00
-- url     : https://prove2.me/theorems/8d2f7106-e1b6-5d77-bc88-d4d3bb55e054
-- title:
--   Config AMatched Descent Statement
-- statement:
--   Definitions and structural lemmas for Config AMatched Descent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAMatchedDescentStatement.lean

import Mathlib
import Definitions.hex_08.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAMatchedDescent
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_d4.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParaSpan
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
open GlobalTheory.Doubling (absE)


