-- Prove2me | Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:01:34.963099+00:00
-- url     : https://prove2.me/theorems/b2d32c64-553e-4e6a-b435-7a2aa5aeb4dd
-- title:
--   Exists Twisted Generators
-- statement:
--   Definitions and structural lemmas for Exists Twisted Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
abbrev chartR (x : κ → Ω) (c : κ) : Subalgebra ℤ Ω := Algebra.adjoin ℤ (Set.range fun j => x j / x c)
variable {E : Type} [AddCommGroup E] [Module Ω E]
def IsSec (x : κ → Ω) (d : ℕ) (t : Ω) : Prop := ∀ c', x c' ≠ 0 → t / x c' ^ d ∈ chartR x c'
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist


