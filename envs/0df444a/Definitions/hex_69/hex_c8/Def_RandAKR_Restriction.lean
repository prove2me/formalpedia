-- Prove2me | Definitions.hex_69.hex_c8.Def_RandAKR_Restriction
-- name    : RandAKR_Restriction
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T08:17:27.683808+00:00
-- url     : https://prove2.me/theorems/69c89fcb-f93c-5042-9e68-077f7b227bba
-- title:
--   Duality, signs and restrictions of a Boolean function
-- statement:
--   Let $h:2^\Omega\to\{0,1\}$ be a Boolean function. This file records duality and restrictions on the original function, so that a restriction of a graph property can still be evaluated on graphs.
--
--   The dual of $h$ is
--   $$h^*(X)=1-h(\Omega\setminus X).$$
--   A restriction is a pair of disjoint coordinate sets: the free set $\Lambda$ and the background $\Gamma$ of coordinates fixed to $1$; all remaining coordinates are fixed to $0$. The restricted function is $X\mapsto h(\Gamma\cup X)$ for $X\subseteq\Lambda$. The two *signs* are $h$ and $h^*$. On the dual sign the background is $\Omega\setminus(\Lambda\cup\Gamma)$, in accordance with
--   $$(h_{\Lambda,\Gamma})^*=(h^*)_{\Lambda,\,\Omega\setminus(\Lambda\cup\Gamma)}.$$
--
--   The file defines when a sign accepts a set of free coordinates, when a restriction is nonconstant, what a minterm (an inclusion-minimal accepted input) of a restriction is, and how to restrict further to a smaller free set while fixing all other free coordinates to one common value.
--
--   The same definitions serve simple graphs and bipartite graphs, because both form Boolean algebras under edge inclusion.
--
--   **Formalization Note** The sign is a Boolean: `true` for $h$ and `false` for $h^*$. Inputs range over an arbitrary Boolean algebra, instantiated by `SimpleGraph V` and by `Set (U × V)`.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 3, Section 2, "Restrictions and duality" and "Certificates and packing"; p. 5, Section 3 (the two signs; restrictions on a template)

import Mathlib

/-!
# Duality, signs and restrictions

Source: X. Sun, C. Wang, arXiv:2612.06110v2, Section 2 ("Restrictions and duality") and the
convention of Section 3 calling `f` and its dual the two signs.

Everything is stated for a Boolean algebra `B` of inputs. The two instances used are
`B = SimpleGraph V` (simple graphs on `V`, ordered by edge inclusion, with `Gᶜ` the complementary
graph) and `B = Set (U × V)` (bipartite graphs, i.e. sets of cells of a matrix).
-/

namespace RandAKR

variable {B : Type} [BooleanAlgebra B]

/-- The dual `h*(X) = 1 - h(Ω \ X)`. -/
def dual (h : B → Bool) : B → Bool := fun X => !h Xᶜ

/-- `h` takes both values. -/
def IsNontrivial (h : B → Bool) : Prop := (∃ X, h X = true) ∧ ∃ X, h X = false

/-- The two signs: `true` stands for `h` itself and `false` for its dual. -/
def signed (h : B → Bool) : Bool → B → Bool
  | true => h
  | false => dual h

/-- A restriction, recorded on the original function: `free` is the set of free coordinates and
`fixed` the set of fixed coordinates whose value is `1`; all other coordinates are fixed to `0`. -/
structure Restriction (B : Type) [BooleanAlgebra B] where
  /-- the free coordinates `Λ` -/
  free : B
  /-- the background `Γ`, disjoint from `Λ` -/
  fixed : B
  disjoint : Disjoint free fixed

namespace Restriction

/-- The background of the restriction on each sign: `Γ` for `h`, and `Ω \ (Λ ∪ Γ)` for the
dual. -/
def background (ρ : Restriction B) : Bool → B
  | true => ρ.fixed
  | false => (ρ.free ⊔ ρ.fixed)ᶜ

/-- In the restriction `ρ` of `h`, the sign `s` accepts the input `X`, a set of free
coordinates. -/
def Accepts (ρ : Restriction B) (h : B → Bool) (s : Bool) (X : B) : Prop :=
  X ≤ ρ.free ∧ signed h s (ρ.background s ⊔ X) = true

/-- The restriction takes both values. -/
def Nonconstant (ρ : Restriction B) (h : B → Bool) : Prop :=
  (∃ X ≤ ρ.free, h (ρ.fixed ⊔ X) = true) ∧ ∃ X ≤ ρ.free, h (ρ.fixed ⊔ X) = false

/-- `P` is a minterm (an inclusion-minimal positive witness) of the restriction on the sign `s`. -/
def IsMinterm (ρ : Restriction B) (h : B → Bool) (s : Bool) (P : B) : Prop :=
  Minimal (ρ.Accepts h s) P

/-- Restrict further to the free coordinates in `Λ`, fixing every other free coordinate to the same
value: `1` if `fill` is `true`, and `0` otherwise. -/
def narrow (ρ : Restriction B) (Λ : B) (fill : Bool) : Restriction B where
  free := ρ.free ⊓ Λ
  fixed := if fill then ρ.fixed ⊔ (ρ.free \ Λ) else ρ.fixed
  disjoint := by
    have h1 : Disjoint (ρ.free ⊓ Λ) ρ.fixed := ρ.disjoint.mono_left inf_le_left
    cases fill
    · simpa using h1
    · simpa using ⟨h1, disjoint_sdiff_self_right.mono_left inf_le_right⟩

end Restriction

end RandAKR


