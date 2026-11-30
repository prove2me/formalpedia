-- Prove2me | Definitions.hex_8b.hex_53.Def_B66P0607
-- name    : B66P0607
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:20:58.648644+00:00
-- url     : https://prove2.me/theorems/8b53b06c-8768-5709-9ec2-dd3df1483b01
-- title:
--   Rectangle-free supports, star layouts, and terminal residual matchings
-- statement:
--   A layout assigns each occupied cell to a row or column endpoint. Groups of size at least two are stars centered at that endpoint. A layout is terminal when distinct singletons share no endpoint and no singleton touches a star center.
-- source:
--   Formalized research result, inventory entry P06-07.

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset

namespace StarMerge
variable {R C : Type*} [DecidableEq R] [DecidableEq C]
abbrev Edge (R C : Type*) := R × C
abbrev Vertex (R C : Type*) := R ⊕ C

def touch (e : Edge R C) (v : Vertex R C) : Prop := v=Sum.inl e.1 ∨ v=Sum.inr e.2
instance (e : Edge R C) (v : Vertex R C) : Decidable (touch e v) := inferInstanceAs (Decidable (_ ∨ _))

def cover (E : Finset (Edge R C)) (D : Finset (Vertex R C)) : Prop :=
  ∀ e∈E, Sum.inl e.1∈D ∨ Sum.inr e.2∈D
instance (E : Finset (Edge R C)) (D : Finset (Vertex R C)) : Decidable (cover E D) :=
  inferInstanceAs (Decidable (∀ e∈E, Sum.inl e.1∈D ∨ Sum.inr e.2∈D))

def rectangleFree (E : Finset (Edge R C)) : Prop :=
  ∀ r r' c c', r≠r' → c≠c' → (r,c)∈E → (r,c')∈E → (r',c)∈E → (r',c')∉E

def rectangular (A : Finset (Edge R C)) : Prop :=
  ∀ e∈A, ∀ f∈A, (e.1,f.2)∈A

/-- A partition into singleton items or stars is obtained by assigning each
occupied cell to one incident vertex. A singleton may be assigned to either
endpoint without changing the induced partition. -/
structure Layout (E : Finset (Edge R C)) where
  pivot : Edge R C → Vertex R C
  valid : ∀ e∈E, touch e (pivot e)

def fiber {E : Finset (Edge R C)} (L : Layout E) (v : Vertex R C) : Finset (Edge R C) := E.filter (L.pivot ·=v)
def used {E : Finset (Edge R C)} (L : Layout E) : Finset (Vertex R C) := E.image L.pivot
def count {E : Finset (Edge R C)} (L : Layout E) : ℕ := (used L).card
def centers {E : Finset (Edge R C)} (L : Layout E) : Finset (Vertex R C) := (used L).filter (fun v => 2≤(fiber L v).card)

def residual (E : Finset (Edge R C)) (D : Finset (Vertex R C)) : Finset (Edge R C) :=
  E.filter fun e => Sum.inl e.1∉D ∧ Sum.inr e.2∉D

def matching (E : Finset (Edge R C)) : Prop :=
  ∀ e∈E, ∀ f∈E, ∀ v, touch e v → touch f v → e=f

def terminal {E : Finset (Edge R C)} (L : Layout E) : Prop :=
  (∀ e∈E, (fiber L (L.pivot e)).card=1 → ∀ v∈centers L, ¬touch e v) ∧
  matching (E.filter fun e => (fiber L (L.pivot e)).card=1)

end StarMerge


