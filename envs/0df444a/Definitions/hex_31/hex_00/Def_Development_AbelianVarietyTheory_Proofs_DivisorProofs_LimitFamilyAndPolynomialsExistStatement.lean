-- Prove2me | Definitions.hex_31.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyAndPolynomialsExistStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyAndPolynomialsExistStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:48:09.90796+00:00
-- url     : https://prove2.me/theorems/31009d80-a496-5a5d-8c8b-7443cbd0462c
-- title:
--   Limit Family And Polynomials Exist Statement
-- statement:
--   Definitions and structural lemmas for Limit Family And Polynomials Exist Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitFamilyAndPolynomialsExistStatement.lean

import Mathlib
import Definitions.hex_5b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyAndPolynomialsExist
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O


