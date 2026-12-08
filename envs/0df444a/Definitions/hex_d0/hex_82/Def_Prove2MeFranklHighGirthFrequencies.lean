-- Prove2me | Definitions.hex_d0.hex_82.Def_Prove2MeFranklHighGirthFrequencies
-- name    : Prove2MeFranklHighGirthFrequencies
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:38:17.876726+00:00
-- url     : https://prove2.me/theorems/d0823893-b2e2-5dae-99a9-faea686ff530
-- title:
--   All-point frequency bounds for regular uniform union generators — definitions
-- statement:
--   The family of unions consists of distinct unions of all subcollections of the finite generator family, including the empty subcollection. A point’s frequency counts each union containing it once. The incidence graph has ground points on one side and actual generators on the other, joined by containment. Girth at least g excludes every injective cyclic sequence of length from three to g−1.
-- source:
--   Frankl’s conjecture, three-regular generator incidence subclasses, https://arxiv.org/abs/2607.24414

import Mathlib

namespace Prove2MeFranklHighGirthFrequencies

def Generated {V : Type*} [DecidableEq V] (F : Finset (Finset V)) : Finset (Finset V) :=
  F.powerset.image (fun T => T.biUnion id)

def frequency {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (x : V) : ℕ :=
  ((Generated F).filter (fun T => x ∈ T)).card

def ThreeRegular {V : Type*} [DecidableEq V] (F : Finset (Finset V)) : Prop :=
  ∀ x, (F.filter (fun B => x ∈ B)).card=3

abbrev Vertex {V : Type*} [DecidableEq V] (F : Finset (Finset V)) :=
  V ⊕ {B : Finset V // B ∈ F}

def Incident {V : Type*} [DecidableEq V] {F : Finset (Finset V)} (u v : Vertex F) : Prop :=
  match u,v with
  | .inl x,.inr b => x ∈ b.val
  | .inr b,.inl x => x ∈ b.val
  | _,_ => False

def GirthAtLeast {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (g : ℕ) : Prop :=
  ∀ k : ℕ, 3 ≤ k → k < g → ¬ ∃ p : Fin k ↪ Vertex F,
    ∀ i j : Fin k, j.val=(i.val+1)%k → Incident (p i) (p j)

end Prove2MeFranklHighGirthFrequencies


