-- Prove2me | Definitions.hex_b8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeDifferenceTendsZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeDifferenceTendsZeroStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T07:09:06.021486+00:00
-- url     : https://prove2.me/theorems/b823f7de-8ae1-5479-93c4-7e30fe5ed59a
-- title:
--   Arithmetic Degree Difference Tends Zero Statement
-- statement:
--   Definitions and structural lemmas for Arithmetic Degree Difference Tends Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeDifferenceTendsZeroStatement.lean

import Mathlib
import Definitions.hex_f1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeDifferenceTendsZero
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology


