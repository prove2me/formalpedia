-- Prove2me | Definitions.hex_79.hex_9e.Def_Prove2MeErdosHajnalMixedOrdinalChromatic
-- name    : Prove2MeErdosHajnalMixedOrdinalChromatic
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:31:00.161834+00:00
-- url     : https://prove2.me/theorems/799e0290-3442-5c0d-afc6-3c67b46dfd17
-- title:
--   The mixed ordinal order spectrum for chromatic incompactness — definitions
-- statement:
--   Use the well-order of the canonical type of an ordinal. A coloring maps vertices properly into a type of the specified cardinality. Exact global colorability excludes every smaller cardinal. An ordinal witness colors all induced subgraphs of smaller inherited order type, while a cardinal-local witness tests smaller cardinalities. All powers and products in the conclusion are ordinal operations.
-- source:
--   Erdős–Hajnal, Erdős Problem 919, later conditional mixed-order classification, https://users.renyi.hu/~p_erdos/1969-13.pdf#page=3

import Mathlib

namespace Prove2MeErdosHajnalMixedOrdinalChromatic

universe u

def Colorable {V : Type u} (G : SimpleGraph V) (c : Cardinal.{u}) : Prop :=
  ∃ f : V → c.ord.ToType, ∀ u v, G.Adj u v → f u ≠ f v

def ExactColor {V : Type u} (G : SimpleGraph V) (c : Cardinal.{u}) : Prop :=
  Colorable G c ∧ ∀ d : Cardinal.{u}, d < c → ¬ Colorable G d

def inheritedOrder (τ : Ordinal.{u}) (S : Set τ.ToType) : Ordinal.{u} :=
  Ordinal.type ((· < ·) : S → S → Prop)

def OrdinalWitness (τ : Ordinal.{u}) (μ θ : Cardinal.{u}) : Prop :=
  ∃ G : SimpleGraph τ.ToType, ExactColor G θ ∧
    ∀ S : Set τ.ToType, inheritedOrder τ S < τ → Colorable (G.induce S) μ

def CardinalWitness (κ μ θ : Cardinal.{u}) : Prop :=
  ∃ G : SimpleGraph κ.ord.ToType, ExactColor G θ ∧
    ∀ S : Set κ.ord.ToType, Cardinal.mk S < κ → Colorable (G.induce S) μ

end Prove2MeErdosHajnalMixedOrdinalChromatic


