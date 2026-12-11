-- Prove2me | Definitions.hex_c8.hex_b0.Def_MOP_LocalMinor
-- name    : MOP_LocalMinor
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:37:22.194861+00:00
-- url     : https://prove2.me/theorems/c8b0b8bb-5d0d-5939-84d1-a8ce0f826442

import Definitions.hex_b9.hex_4e.Def_MOP_AlexanderUnion

noncomputable section

namespace MindUploadOpen.LocalMinor

open MindUploadOpen.ConvexCodes
open MindUploadOpen.AlexanderUnion

def simplicialClosure {n : ℕ} (C : Code n) : Code n :=
  {s | ∃ c ∈ C, s ⊆ c}

def faceLink {n : ℕ} (K : Code n) (s : Finset (Fin n)) : Code n :=
  {t | t ∈ K ∧ Disjoint t s ∧ t ∪ s ∈ K}

def LocallyGreat {n : ℕ} (C : Code n) : Prop :=
  ∀ s ∈ simplicialClosure C, s ∉ C →
    Collapsible (faceLink (simplicialClosure C) s)

def LocallyPerfect {n : ℕ} (C : Code n) : Prop :=
  ∀ s ∈ simplicialClosure C, s ∉ C →
    ConvexUnionRepresentable (faceLink (simplicialClosure C) s)

end MindUploadOpen.LocalMinor


