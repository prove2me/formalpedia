-- Prove2me | Definitions.hex_81.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SepOfMinors
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SepOfMinors
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:01:57.807124+00:00
-- url     : https://prove2.me/theorems/81519625-a503-5938-86c5-df972fdb5fa4
-- title:
--   Sep Of Minors
-- statement:
--   Definitions and structural lemmas for Sep Of Minors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/SepOfMinors.lean

import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.V.Pr
open Matrix Polynomial
section
variable {κ : Type} [Field κ]
def ch (β : κˣ) : ℕ → κ := fun m => (β : κ) ^ m
variable (v : κˣ → ℚ)
def Lt (w : ℚ) : Submodule κ (ℕ → κ) := Submodule.span κ (ch '' {β | v β < w})
def Le (w : ℚ) : Submodule κ (ℕ → κ) := Submodule.span κ (ch '' {β | v β ≤ w})
variable {v}
def Lead (v : κˣ → ℚ) (f : ℕ → κ) (β : κˣ) : Prop :=
  ∃ c : κ, c ≠ 0 ∧ ∃ g ∈ Lt v (v β), f = c • ch β + g
def disc3 (a b c : κ) : κ := a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2
end
end UpperTheory.V.Pr


