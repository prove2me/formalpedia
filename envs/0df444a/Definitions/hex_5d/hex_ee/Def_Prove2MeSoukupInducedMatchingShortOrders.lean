-- Prove2me | Definitions.hex_5d.hex_ee.Def_Prove2MeSoukupInducedMatchingShortOrders
-- name    : Prove2MeSoukupInducedMatchingShortOrders
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:31:03.635525+00:00
-- url     : https://prove2.me/theorems/5deea05d-676c-5620-a634-66df38957967
-- title:
--   Hereditary induced matchings and the short-order obstruction in Soukup’s problem — definitions
-- statement:
--   The complement excludes loops and the product requires adjacency in both coordinates. The witness requires each factor to lack a natural-number coloring and their product to admit one. A matching is a sequence of disjoint pairs with exactly the prescribed edges among its endpoints. An open decoder is an open set of binary comparison profiles in the product topology. On realized profiles this is exactly relative openness. Each comparison uses an actual well-order shorter than the ordinal square.
-- source:
--   Soukup, Problem 1.4, ZFC induced-matching and short ordinal comparison obstructions, https://arxiv.org/html/2610.08027v1#S1

import Mathlib

namespace Prove2MeSoukupInducedMatchingShortOrders

universe u

def Compl {V : Type*} (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ¬ G.Adj x y
  symm := ⟨by intro _ _ h; exact ⟨Ne.symm h.1,fun h' => h.2 (G.adj_symm h')⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Product {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj a b := a ≠ b ∧ G.Adj a.1 b.1 ∧ H.Adj a.2 b.2
  symm := ⟨by intro _ _ h; exact ⟨Ne.symm h.1,G.adj_symm h.2.1,H.adj_symm h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def NatColor {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ f : V → ℕ, ∀ u v, G.Adj u v → f u ≠ f v

def Witness {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ NatColor G ∧ ¬ NatColor (Compl G) ∧ NatColor (Product G (Compl G))

def factor {V : Type*} (G : SimpleGraph V) (b : Bool) : SimpleGraph V :=
  if b then Compl G else G

def MonochromaticInducedMatching {V : Type*} (H : SimpleGraph V) (c : H.edgeSet → ℕ) : Prop :=
  ∃ k : ℕ, ∃ f : ℕ × Bool ↪ V,
    (∀ x y : ℕ × Bool, H.Adj (f x) (f y) ↔ x.1=y.1 ∧ x.2 ≠ y.2) ∧
    ∀ i : ℕ, ∃ e : H.edgeSet, e.val=s(f (i,false),f (i,true)) ∧ c e=k

def ShortOpen {V : Type u} (G : SimpleGraph V) : Prop := by
  classical
  exact ∃ o : ℕ → Ordinal.{u}, (∀ i, o i < (Ordinal.omega 1)^ (2 : ℕ)) ∧
    ∃ e : ∀ i, V ↪ (o i).ToType, ∃ U : Set (ℕ → Bool), IsOpen U ∧
      ∀ x y : V, x ≠ y → (G.Adj x y ↔ (fun i => decide (e i x < e i y)) ∈ U)

end Prove2MeSoukupInducedMatchingShortOrders


