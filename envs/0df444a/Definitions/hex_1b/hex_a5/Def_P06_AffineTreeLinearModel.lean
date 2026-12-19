-- Prove2me | Definitions.hex_1b.hex_a5.Def_P06_AffineTreeLinearModel
-- name    : P06_AffineTreeLinearModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T22:29:20.622256+00:00
-- url     : https://prove2.me/theorems/1ba577ee-b10b-5637-82a1-0a8c0f91cced
-- title:
--   Homogeneous source-linear IPS certificates on adaptive affine paths
-- statement:
--   Using the public affine-tree model over F₂, give every original generator, path equation and Boolean slot its own arbitrary polynomial coefficient in the raw variables. The certificate form is the sum of each coefficient times its slot. A leaf must have this form, satisfy the ordinary zero-slot and generator identities, and have semantic total degree plus depth at most the given budget. Every fork adds a fresh path slot and preserves all older slots.
-- source:
--   Source-linear strengthening of the adaptive affine gluing argument in candidate P06:v3:20261218T024545Z:01 (record 2a56be8c). Uses the public P06_AffineTreeModel definition. The earlier P06_AffineTreeIPS theorem gives an unrestricted certificate and is not used to infer source-linearity.

import Definitions.hex_5e.hex_4c.Def_P06_AffineTreeModel

noncomputable section
namespace AffineIPS.Linear
open MvPolynomial

variable {V J : Type}

/-- A separate arbitrary raw polynomial for every clause, path equation and Boolean slot. -/
abbrev Coeff (V J : Type) := J ⊕ V → P V

def form [Fintype V] [Fintype J] (c : Coeff V J) : Cert V J :=
  ∑ s, rename Sum.inl (c s) * X (.inr s)

def proves [Fintype V] [Fintype J] (f : J → P V) (target : P V) (h B : ℕ) : Prop :=
  ∃ c : Coeff V J, (form c).totalDegree + h ≤ B ∧
    plug f false (form c) = 0 ∧ plug f true (form c) = target

/-- Fresh `none` at every fork; `some` preserves all earlier equation and clause slots. -/
def leaves [Fintype V] : Tree V → {J : Type} → [Fintype J] → (J → P V) → ℕ → ℕ → Prop
  | .leaf, _, _, f, h, B => proves f 1 h B
  | .fork q l r, _, _, f, h, B =>
    leaves l (extend f (q.eqn false)) (h + 1) B ∧
    leaves r (extend f (q.eqn true)) (h + 1) B

def Statement : Prop := ∀ {V J : Type} [Fintype V] [Fintype J]
    (t : Tree V) (f : J → P V) (B : ℕ), leaves t f 0 B → proves f 1 0 B

end AffineIPS.Linear


