-- Prove2me | Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsConjOfMinpolyEqOfSeparable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsConjOfMinpolyEqOfSeparable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:47:25.366952+00:00
-- url     : https://prove2.me/theorems/9d9f6db8-8454-54ba-92e2-28c187a6a543
-- title:
--   Units Conj Of Minpoly Eq Of Separable
-- statement:
--   Definitions and structural lemmas for Units Conj Of Minpoly Eq Of Separable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitsConjOfMinpolyEqOfSeparable.lean

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_ee.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairsSameSimilitude
import Definitions.hex_00.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTwistedUnitCommutes
import Definitions.hex_0d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjugatesAlgebraRelation
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitMemOfSpanBaseChange
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.LKCx.ClsReg
end GlobalTheory.LKCx.ClsReg


