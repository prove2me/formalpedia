-- Prove2me | Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:08.693081+00:00
-- url     : https://prove2.me/theorems/2580c027-311c-527a-a444-47a98b8a4317
-- title:
--   LPrim Loc Pf
-- statement:
--   Definitions and structural lemmas for LPrim Loc Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.L_prim_locPf
def AlgPow : Prop := ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A] (ζ ξ : Prim q A),
  ∃ s : Set A, Ideal.span s = ⊤ ∧ ∀ f ∈ s, ∃ (a : (ZMod q)ˣ) (n : ℕ), f ^ n * (ξ.1 - ζ.1 ^ (a : ZMod q).val) = 0
def AlgRoot : Prop := ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A] (ζ : Prim q A) (x : A), x ^ q = 1 →
  ∃ s : Set A, Ideal.span s = ⊤ ∧ ∀ f ∈ s, ∃ a n : ℕ, f ^ n * (x - ζ.1 ^ a) = 0
def EtRoot : Prop := ∀ (U : Scheme.{0}) (p : Polynomial Γ(U, ⊤)), p.Monic → (Nontrivial Γ(U, ⊤) → 0 < p.natDegree) → p.Separable →
  Loc U fun V g => ∃ t : Γ(V, ⊤), (p.map g.appTop.hom).IsRoot t
section Alg
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A]
end Alg
section Idem
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A] (ζ : Prim q A) (x : A)
def yy (a : ℕ) : A := x * ζ.1 ^ (a * (q - 1))
def ee (a : ℕ) : A := (ζ.2.1.unit⁻¹ : Aˣ) * ∑ j ∈ Finset.range q, (yy ζ x a) ^ j
end Idem
end LateralTheory.E.L_prim_locPf


