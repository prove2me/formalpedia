-- Prove2me | Definitions.hex_da.hex_b0.Def_Development_AutomorphicArithmetic_DivisorFrames_TangentVectorsAtFramePointIndependent
-- name    : Development_AutomorphicArithmetic_DivisorFrames_TangentVectorsAtFramePointIndependent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:18:09.429881+00:00
-- url     : https://prove2.me/theorems/dab0aacb-d706-50d4-9a28-6d12972742bd
-- title:
--   Tangent Vectors At Frame Point Independent
-- statement:
--   Definitions and structural lemmas for Tangent Vectors At Frame Point Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/TangentVectorsAtFramePointIndependent.lean

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_db.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeStatementOfDegreeTheorem
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFibreUniformisationAppellHumbertUnitStatement
import Definitions.hex_ad.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFibreIsoUniversalGroupFramedPoint
import Definitions.hex_7c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearLiftPreservingAppellHumbertForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.FlatDegreeCompare


