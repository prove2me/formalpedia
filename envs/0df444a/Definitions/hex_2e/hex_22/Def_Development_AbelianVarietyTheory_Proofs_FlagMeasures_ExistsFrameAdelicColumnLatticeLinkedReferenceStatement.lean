-- Prove2me | Definitions.hex_2e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameAdelicColumnLatticeLinkedReferenceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameAdelicColumnLatticeLinkedReferenceStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T07:03:58.49233+00:00
-- url     : https://prove2.me/theorems/2e2269c8-5622-5603-afc0-8135a210f4f4
-- title:
--   Exists Frame Adelic Column Lattice Linked Reference Statement
-- statement:
--   Definitions and structural lemmas for Exists Frame Adelic Column Lattice Linked Reference Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFrameAdelicColumnLatticeLinkedReferenceStatement.lean

import Mathlib
import Definitions.hex_32.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameAdelicColumnLatticeLinkedReference
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


