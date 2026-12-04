-- Prove2me | Definitions.hex_f9.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowSameCosetScalarCorankOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowSameCosetScalarCorankOneStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:40:21.856421+00:00
-- url     : https://prove2.me/theorems/f987ceaf-92d0-5290-b474-029e59aaf8c1
-- title:
--   Same Row Same Coset Scalar Corank One Statement
-- statement:
--   Definitions and structural lemmas for Same Row Same Coset Scalar Corank One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SameRowSameCosetScalarCorankOneStatement.lean

import Mathlib
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowSameCosetScalarCorankOne
import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


