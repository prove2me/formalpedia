-- Prove2me | Definitions.hex_f8.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDual
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDual
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T19:36:37.672564+00:00
-- url     : https://prove2.me/theorems/f8f3e2b2-f89b-56d0-b568-8b9c8fd5d79c
-- title:
--   Apply Word Mem Dual
-- statement:
--   Definitions and structural lemmas for Apply Word Mem Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ApplyWordMemDual.lean

import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Definitions.hex_0d.hex_a8.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQRowDivAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
def liftWord {n : ℕ} (w : List (Fin n × Fin n × ℕ)) : List (Fin (n + 1) × Fin (n + 1) × ℕ) :=
  w.map fun x => (x.1.castSucc, x.2.1.castSucc, x.2.2)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


