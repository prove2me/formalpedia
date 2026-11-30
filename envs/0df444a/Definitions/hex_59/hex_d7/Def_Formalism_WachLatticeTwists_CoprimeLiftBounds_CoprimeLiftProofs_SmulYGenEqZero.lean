-- Prove2me | Definitions.hex_59.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SmulYGenEqZero
-- name    : Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SmulYGenEqZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:04:57.360785+00:00
-- url     : https://prove2.me/theorems/59d7a839-7b55-5108-9487-22a9b3b27744
-- title:
--   Smul YGen Eq Zero
-- statement:
--   Definitions and structural lemmas for Smul YGen Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CoprimeLiftBounds/CoprimeLiftProofs/SmulYGenEqZero.lean

import Definitions.hex_74.hex_62.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_ImportsAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG
section SlopeTestRemainingChoices
variable {O : Type*} [CommRing O] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module O M]
def cobZ (ρ : Representation O G M) (v : M) : coZ1s ρ :=
  ⟨coD0 ρ v, fun g h => by
    show ρ (g * h) v - v = (ρ g v - v) + ρ g (ρ h v - v)
    rw [map_mul, map_sub, Module.End.mul_apply]; abel⟩
end SlopeTestRemainingChoices
section Y
variable {A T' G : Type*} [Ring A] [CommRing T'] [Algebra T' A] [Group G]
end Y
end Formalism.RepresentationBoundsCohomology.BR


