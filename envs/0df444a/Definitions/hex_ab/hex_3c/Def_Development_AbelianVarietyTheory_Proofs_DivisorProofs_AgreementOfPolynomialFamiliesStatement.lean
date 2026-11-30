-- Prove2me | Definitions.hex_ab.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreementOfPolynomialFamiliesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreementOfPolynomialFamiliesStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:46:51.528817+00:00
-- url     : https://prove2.me/theorems/ab3c8b70-602d-50d8-8eb3-09f4ff0e923a
-- title:
--   Agreement Of Polynomial Families Statement
-- statement:
--   Definitions and structural lemmas for Agreement Of Polynomial Families Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AgreementOfPolynomialFamiliesStatement.lean

import Mathlib
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreementOfPolynomialFamilies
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


