-- Prove2me | Definitions.hex_98.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistedSylvesterSqMulDetPowEqResultantSqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistedSylvesterSqMulDetPowEqResultantSqStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T18:51:27.35949+00:00
-- url     : https://prove2.me/theorems/98399b73-b47b-517c-b165-cacdf9c414cd
-- title:
--   Det Twisted Sylvester Sq Mul Det Pow Eq Resultant Sq Statement
-- statement:
--   Definitions and structural lemmas for Det Twisted Sylvester Sq Mul Det Pow Eq Resultant Sq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetTwistedSylvesterSqMulDetPowEqResultantSqStatement.lean

import Mathlib
import Definitions.hex_af.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistedSylvesterSqMulDetPowEqResultantSq
import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


