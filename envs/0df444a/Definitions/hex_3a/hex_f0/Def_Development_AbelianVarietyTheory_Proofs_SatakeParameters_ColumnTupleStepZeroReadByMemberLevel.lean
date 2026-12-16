-- Prove2me | Definitions.hex_3a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnTupleStepZeroReadByMemberLevel
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnTupleStepZeroReadByMemberLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:38:14.262102+00:00
-- url     : https://prove2.me/theorems/3af05ee1-0fa8-562f-b539-eddc6bc0b545
-- title:
--   Column Tuple Step Zero Read By Member Level
-- statement:
--   Definitions and structural lemmas for Column Tuple Step Zero Read By Member Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnTupleStepZeroReadByMemberLevel.lean

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_b3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartsReadingStepZero
import Definitions.hex_fe.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroChartOfMemberLevelStatement
import Definitions.hex_62.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroLevelCharacterEqReferenceTupleStatement
import Definitions.hex_c5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberRepresentativeMovedAtTwistEqTupleFramesStatement
import Definitions.hex_e6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroLevelReadAsReferenceStatement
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
noncomputable section
namespace GlobalTheory.TwU.AtTrue.StepZeroRead
end GlobalTheory.TwU.AtTrue.StepZeroRead
end


