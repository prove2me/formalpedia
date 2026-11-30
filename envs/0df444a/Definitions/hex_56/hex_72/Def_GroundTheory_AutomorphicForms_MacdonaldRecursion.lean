-- Prove2me | Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
-- name    : GroundTheory_AutomorphicForms_MacdonaldRecursion
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T15:26:12.426616+00:00
-- url     : https://prove2.me/theorems/56720f44-8f93-5d2e-b530-c4c38b4b60d7
-- title:
--   Macdonald Recursion
-- statement:
--   Definitions and structural lemmas for Macdonald Recursion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Theorems.hex_6e.hex_ac.Thm_GroundTheory_Automorphic_Spherical_tailEmb_injective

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
open Finset
variable {n : ℕ}
def initSeg {r : ℕ} (hr : r ≤ n) : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hr)
def tailSet {m : ℕ} (hm : m ≤ n) : Finset (Fin n) :=
  Finset.univ.map ⟨tailEmb hm, tailEmb_injective hm⟩
end Spherical
end GroundTheory.Automorphic


