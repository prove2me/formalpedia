-- Prove2me | Definitions.hex_37.hex_c3.Def_Development_AutomorphicArithmetic_DivisorFrames_TangentFamiliesDistinctEmbeddingsIndependent
-- name    : Development_AutomorphicArithmetic_DivisorFrames_TangentFamiliesDistinctEmbeddingsIndependent
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T17:53:30.374104+00:00
-- url     : https://prove2.me/theorems/37c3272f-3066-598c-9319-61d7bd8898c1
-- title:
--   Tangent Families Distinct Embeddings Independent
-- statement:
--   Definitions and structural lemmas for Tangent Families Distinct Embeddings Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/TangentFamiliesDistinctEmbeddingsIndependent.lean

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_db.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeStatementOfDegreeTheorem
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
import Definitions.hex_de.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameTangentVectorsOfIsGrpPullback
import Definitions.hex_26.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackBasisLiftCompatible
import Definitions.hex_e0.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTanAtOfGenericFibre
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.FlatDegreeCompare


