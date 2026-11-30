-- Prove2me | Definitions.hex_23.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColAddGenRenameCastSucc
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColAddGenRenameCastSucc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:26:20.941554+00:00
-- url     : https://prove2.me/theorems/2301c4f9-c0e4-4fc4-a080-108755849bec
-- title:
--   Col Add Gen Rename Cast Succ
-- statement:
--   Definitions and structural lemmas for Col Add Gen Rename Cast Succ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ColAddGenRenameCastSucc.lean

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
namespace GlobalTheory.Branching.AddColumn
end GlobalTheory.Branching.AddColumn


