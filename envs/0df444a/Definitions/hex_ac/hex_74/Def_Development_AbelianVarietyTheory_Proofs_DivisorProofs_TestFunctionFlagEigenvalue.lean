-- Prove2me | Definitions.hex_ac.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestFunctionFlagEigenvalue
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestFunctionFlagEigenvalue
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T02:45:38.688536+00:00
-- url     : https://prove2.me/theorems/ac749aa4-fca3-54d6-bd22-9bc21cad83b2
-- title:
--   Test Function Flag Eigenvalue
-- statement:
--   Definitions and structural lemmas for Test Function Flag Eigenvalue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TestFunctionFlagEigenvalue.lean

import Mathlib
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HhPowerSumEqBoundaryFormStatement
import Definitions.hex_fb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegreeStatement
import Definitions.hex_0a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryFormEqBlockMinusLowStatement
import Definitions.hex_37.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockFormCurveClassDegreeSumStatement
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.FlagForm


