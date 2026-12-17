-- Prove2me | Definitions.hex_2c.hex_c6.Def_EnsembleSpaces_Defs
-- name    : EnsembleSpaces_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-17T18:01:15.006533+00:00
-- url     : https://prove2.me/theorems/2cc6b9de-130e-5863-a2c6-ac57ad72471b
-- title:
--   Convex spaces (Axiom of mixture) and affine/biaffine maps
-- statement:
--   The Axiom of mixture transplanted verbatim as a ConvexSpace structure: a topological type with mixing mix p a b = p*a+(1-p)*b satisfying identity, idempotence, commutativity, skewed associativity, and continuity. Also IsAffine (preserves mixing) and IsBiaffine (affine in each argument). These are the convex-space notions of the ensemble-spaces program.
-- source:
--   https://assumptionsofphysics.org/problems/020-ComposableSpace ; https://github.com/assumptionsofphysics/book/blob/master/pm_EnsembleSpaces.tex

import Mathlib

namespace EnsembleSpaces

/-- A convex space (ensemble space): the Axiom of mixture. A topological type with a mixing
operation `mix p a b = p·a + (1-p)·b` satisfying identity, idempotence, commutativity,
skewed associativity, and continuity (verbatim from the source). -/
structure ConvexSpace where
  carrier : Type
  [top : TopologicalSpace carrier]
  mix : ℝ → carrier → carrier → carrier
  identity : ∀ a b, mix 1 a b = a
  idempotent : ∀ p a, mix p a a = a
  commutative : ∀ p a b, mix p a b = mix (1 - p) b a
  associative : ∀ (p₁ p₃ : ℝ) (e₁ e₂ e₃ : carrier),
    0 ≤ p₁ → p₁ < 1 → 0 ≤ p₃ → p₃ < 1 → p₁ + p₃ ≤ 1 →
    mix p₁ e₁ (mix ((1 - p₁ - p₃) / (1 - p₁)) e₂ e₃) =
      mix (1 - p₃) (mix (p₁ / (1 - p₃)) e₁ e₂) e₃
  continuous_mix : Continuous (fun x : ℝ × carrier × carrier => mix x.1 x.2.1 x.2.2)

/-- An affine map between convex spaces preserves mixing. -/
def IsAffine (A B : ConvexSpace) (f : A.carrier → B.carrier) : Prop :=
  ∀ p a₁ a₂, f (A.mix p a₁ a₂) = B.mix p (f a₁) (f a₂)

/-- A biaffine map is affine in each argument separately. -/
def IsBiaffine (A B C : ConvexSpace) (f : A.carrier × B.carrier → C.carrier) : Prop :=
  (∀ b, IsAffine A C (fun a => f (a, b))) ∧ (∀ a, IsAffine B C (fun b => f (a, b)))

end EnsembleSpaces


