-- Prove2me | Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
-- name    : GroundTheory_AutomorphicForms_MacdonaldNormalization
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T15:31:53.94555+00:00
-- url     : https://prove2.me/theorems/725153ac-849f-53ba-b229-b5ba5b09d7de
-- title:
--   Macdonald Normalization
-- statement:
--   Definitions and structural lemmas for Macdonald Normalization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
namespace Spherical
open AddMonoidAlgebra Finset
variable {n : ℕ}
def vPoly (m : ℕ) (t : ℂ) : ℂ := ∏ k ∈ Finset.range m, (1 - t ^ (k + 1)) / (1 - t)
def revPoint (t : ℂ) (ht : t ≠ 0) : Fin n → ℂˣ := fun i => Units.mk0 (t ^ (n - 1 - (i : ℕ))) (pow_ne_zero _ ht)
end Spherical
end GroundTheory.Automorphic


