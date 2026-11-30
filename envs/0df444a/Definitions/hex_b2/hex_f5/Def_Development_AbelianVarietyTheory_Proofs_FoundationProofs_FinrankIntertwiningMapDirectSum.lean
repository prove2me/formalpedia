-- Prove2me | Definitions.hex_b2.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankIntertwiningMapDirectSum
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankIntertwiningMapDirectSum
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:08:01.088048+00:00
-- url     : https://prove2.me/theorems/b2f5e2a7-66b2-4520-a144-352a49e45e7a
-- title:
--   Finrank Intertwining Map Direct Sum
-- statement:
--   Definitions and structural lemmas for Finrank Intertwining Map Direct Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankIntertwiningMapDirectSum.lean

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
namespace GlobalTheory.IntertwinerSum
open Representation
variable {k G ι U W : Type} [Field k] [Group G] [Fintype ι] {V : ι → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [AddCommGroup U] [Module k U]
  [AddCommGroup W] [Module k W]
end GlobalTheory.IntertwinerSum


