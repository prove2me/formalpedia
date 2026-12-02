-- Prove2me | Definitions.hex_b9.hex_00.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_G6Decomposition
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_G6Decomposition
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T09:37:01.952286+00:00
-- url     : https://prove2.me/theorems/b900a87f-887f-5a8c-b87e-62b7619d12ae
-- title:
--   G6 Decomposition
-- statement:
--   Definitions and structural lemmas for G6 Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/G6Decomposition.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.Reformulated.B.StringRepresentationDecomposition
open Matrix
section
variable {K : Type*} [NormedField K]
def Small {a b : Type*} (A : Matrix a b K) : Prop := ∀ i j, ‖A i j‖ ≤ 1
def Good {a : Type*} [Fintype a] [DecidableEq a] (A : Matrix a a K) : Prop :=
  Small A ∧ ∃ B : Matrix a a K, Small B ∧ A * B = 1
def Smith {a : Type*} [Fintype a] [DecidableEq a] (M : Matrix a a K) : Prop :=
  ∃ (U V : Matrix a a K) (d : a → K), Good U ∧ Good V ∧ M = U * diagonal d * V
end
end UpperTheory.Reformulated.B.StringRepresentationDecomposition


