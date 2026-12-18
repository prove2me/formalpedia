-- Prove2me | Definitions.hex_09.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComparisonDataStatementsAtSiteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComparisonDataStatementsAtSiteStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-17T23:11:59.623784+00:00
-- url     : https://prove2.me/theorems/09d5e87e-8d49-55ec-a771-240c057e0edc
-- title:
--   Comparison Data Statements At Site Statement
-- statement:
--   Definitions and structural lemmas for Comparison Data Statements At Site Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ComparisonDataStatementsAtSiteStatement.lean

import Mathlib
import Definitions.hex_60.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComparisonDataStatementsAtSite
import Definitions.hex_83.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingYAlt
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_48.hex_72.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_GramLevelZeroEqReindex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.MainNotions.G.KAat Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.Port
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


