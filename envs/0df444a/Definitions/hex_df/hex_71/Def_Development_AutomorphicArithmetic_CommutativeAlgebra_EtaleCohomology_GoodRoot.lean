-- Prove2me | Definitions.hex_df.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:41:33.140189+00:00
-- url     : https://prove2.me/theorems/df710b43-d3cf-5a59-b9b8-4870f6c6b958
-- title:
--   Good Root
-- statement:
--   Definitions and structural lemmas for Good Root, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/GoodRoot.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing
namespace UpperTheory.Et
structure TC (A D : Type) [CommRing A] [CommRing D] [Algebra A D] where
  B : Subalgebra A D
  C : Subalgebra A D
  t : D
  s : D
  ts : t * s = 1
  tB : t ∈ B
  sC : s ∈ C
  locB : ∀ x, ∃ k : ℕ, t ^ k * x ∈ B
  locC : ∀ x, ∃ k : ℕ, s ^ k * x ∈ C
variable {A D : Type} [CommRing A] [CommRing D] [Algebra A D]
def TC.Int (T : TC A D) : Prop :=
  (∀ x ∈ T.B, IsIntegral (Algebra.adjoin A {T.t}) x) ∧ ∀ x ∈ T.C, IsIntegral (Algebra.adjoin A {T.s}) x
def TC.Fin (T : TC A D) : Prop :=
  ∃ X : Finset D, (∀ x ∈ X, x ∈ T.B) ∧ ∀ b ∈ T.B, b ∈ Submodule.span A {y | ∃ x ∈ X, ∃ i : ℕ, y = T.t ^ i * x}
def TC.S (T : TC A D) (j : ℕ) : Submodule A D :=
  Subalgebra.toSubmodule T.B ⊓ (Subalgebra.toSubmodule T.C).comap (LinearMap.mulLeft A (T.s ^ j))
def TC.Coord (T : TC A D) : Prop :=
  ∃ (ι : Type) (β : Module.Basis ι A D) (U : Set ι) (V : ℕ → Set ι), Subalgebra.toSubmodule T.B = Submodule.span A (β '' U) ∧
    ∀ j, (Subalgebra.toSubmodule T.C).comap (LinearMap.mulLeft A (T.s ^ j)) = Submodule.span A (β '' V j) ∧ (U ∩ V j).Finite
def mm [IsLocalRing A] (S : Subalgebra A D) : Submodule A D := maximalIdeal A • Subalgebra.toSubmodule S
def Roots (S : Subalgebra A D) : Prop := ∀ p : Polynomial S, p.Monic → 0 < p.natDegree → ∃ a, p.eval a = 0
def GoodRoot (q : ℕ) {S : Type} [CommRing S] (ζ : S) : Prop :=
  ζ ^ q = 1 ∧ (∀ a b : ZMod q, a ≠ b → IsUnit (ζ ^ a.val - ζ ^ b.val)) ∧
    ∀ (S' : Type) [CommRing S'] (φ : S →+* S') (x : S'), x ^ q - 1 = ∏ a ∈ Finset.range q, (x - φ ζ ^ a)
end UpperTheory.Et
end


