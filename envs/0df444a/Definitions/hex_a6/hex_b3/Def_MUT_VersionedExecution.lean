-- Prove2me | Definitions.hex_a6.hex_b3.Def_MUT_VersionedExecution
-- name    : MUT_VersionedExecution
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:54:48.971497+00:00
-- url     : https://prove2.me/theorems/a6b384e9-464b-56e0-8458-15b09b143ce0
-- title:
--   Versioned implementation states, migrations, and abstract updates
-- statement:
--   An event is either migration to the next generation or an ordinary update at the current generation. The abstract model ignores migrations and applies its own update on ordinary input.
-- source:
--   MUT-C21, https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.vhhkqh9qi58k#heading=h.s0je5gl104s

import Mathlib.Data.List.Basic

noncomputable section

namespace MindUploadingTheory

def versionedStep {X : ℕ → Type} {U : Type}
    (migrate : (i : ℕ) → X i → X (i + 1))
    (update : (i : ℕ) → X i → U → X i)
    (state : Sigma X) (event : Option U) : Sigma X :=
  match event with
  | none => ⟨state.1 + 1, migrate state.1 state.2⟩
  | some input => ⟨state.1, update state.1 state.2 input⟩

def abstractStep {Z U : Type} (update : Z → U → Z)
    (state : Z) (event : Option U) : Z :=
  match event with
  | none => state
  | some input => update state input

end MindUploadingTheory


