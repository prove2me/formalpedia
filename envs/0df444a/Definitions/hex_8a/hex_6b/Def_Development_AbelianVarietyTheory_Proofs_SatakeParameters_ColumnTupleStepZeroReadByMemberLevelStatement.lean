-- Prove2me | Definitions.hex_8a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnTupleStepZeroReadByMemberLevelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnTupleStepZeroReadByMemberLevelStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:16:56.880499+00:00
-- url     : https://prove2.me/theorems/8a6bd5bf-6795-59f8-995f-ceacf0c777ae
-- title:
--   Column Tuple Step Zero Read By Member Level Statement
-- statement:
--   Definitions and structural lemmas for Column Tuple Step Zero Read By Member Level Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnTupleStepZeroReadByMemberLevelStatement.lean

import Mathlib
import Definitions.hex_3a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnTupleStepZeroReadByMemberLevel
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


