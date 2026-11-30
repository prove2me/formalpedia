-- Prove2me | Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
-- name    : Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T19:21:27.395124+00:00
-- url     : https://prove2.me/theorems/3b316356-0536-57cf-9f07-c33141a97276
-- title:
--   Univ Part
-- statement:
--   Definitions and structural lemmas for Univ Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/UnivPart.lean

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows
open Module
section Lattice
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {r : ℕ}
def saturation (ϖ : O) (T : Submodule O (Fin r → O)) : Submodule O (Fin r → O) where
  carrier := {v | ∃ n : ℕ, ϖ ^ n • v ∈ T}
  add_mem' := by
    rintro v w ⟨n, hn⟩ ⟨k, hk⟩
    refine ⟨n + k, ?_⟩
    rw [smul_add, pow_add]
    refine T.add_mem ?_ ?_
    · rw [mul_comm, ← smul_smul]; exact T.smul_mem _ hn
    · rw [← smul_smul]; exact T.smul_mem _ hk
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c v ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [smul_comm]
    exact T.smul_mem c hn
end Lattice
end Formalism.ExponentWindows


