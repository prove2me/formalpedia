-- Prove2me | Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_Interlace
-- name    : Formalism_LocalToGlobal_HermitianForms_Interlace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:58:27.73365+00:00
-- url     : https://prove2.me/theorems/70301c7d-7d63-4afa-8827-e4407253523e
-- title:
--   Interlace
-- statement:
--   Definitions and structural lemmas for Interlace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/Interlace.lean

import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.L2.Forms
open Formalism.BasicNotions
def uN {R : Ranks} (h : HCParam R) (j : ℕ) : ℚ := if hj : j < R.k then h.u ⟨j, hj⟩ else 0
def vN {R : Ranks} (h : HCParam R) (j : ℕ) : ℚ := if hj : j < R.k - 1 then h.v ⟨j, hj⟩ else 0
def bN {R : Ranks} (h : HCParam R) (j : ℕ) : ℚ := if hj : j < R.m then h.b ⟨j, hj⟩ else 0
def eN {R : Ranks} (h : HCParam R) (j : ℕ) : ℚ := if hj : j < R.m then h.e ⟨j, hj⟩ else 0
def lamQ (R : Ranks) (h : HCParam R) (n : ℕ) : ℚ :=
  if n < R.k then uN h n - (((R.k : ℚ) - 1) / 2 - n)
  else -wG R (eN h ((n - R.k) / (R.t + 1))) ((n - R.k) / (R.t + 1) + 1)
def sgQ (R : Ranks) (h : HCParam R) (n : ℕ) : ℚ :=
  ((R.m : ℚ) * ((R.t : ℚ) + 1)) / 2 +
  (if n < R.k - 1 then vN h n
   else if (n - (R.k - 1)) % (R.t + 1) = 0 then -bN h ((n - (R.k - 1)) / (R.t + 1))
     else -eN h ((n - (R.k - 1)) / (R.t + 1)) + ((R.t : ℚ) - 1) / 2 - ((((n - (R.k - 1)) % (R.t + 1) : ℕ) : ℚ) - 1))
  - (((R.k : ℚ) + (R.m : ℚ) * ((R.t : ℚ) + 1) - 2) / 2 - n)
end Formalism.L2.Forms


