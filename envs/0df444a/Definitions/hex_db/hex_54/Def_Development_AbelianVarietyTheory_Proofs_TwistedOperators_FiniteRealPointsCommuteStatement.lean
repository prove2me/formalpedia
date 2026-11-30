-- Prove2me | Definitions.hex_db.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteRealPointsCommuteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteRealPointsCommuteStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:57:09.357914+00:00
-- url     : https://prove2.me/theorems/db540731-827e-577c-b2b2-094145433c19
-- title:
--   Finite Real Points Commute Statement
-- statement:
--   Definitions and structural lemmas for Finite Real Points Commute Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteRealPointsCommuteStatement.lean

import Mathlib
import Definitions.hex_0c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteRealPointsCommute
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar


