-- Prove2me | Definitions.hex_24.hex_85.Def_Family155M3_ResidueTransversal
-- name    : Family155M3_ResidueTransversal
-- status  : Definition
-- author  : @queelius
-- created : 2026-12-05T10:28:19.169863+00:00
-- url     : https://prove2.me/theorems/2485d275-f288-5523-93c8-ddc2a281943d
-- title:
--   Integer lifts of residue triples
-- statement:
--   Integer lattice vectors, residue triples, canonical lifts, bounded lift offsets, and the requested differences.
-- source:
--   https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Geometry/PeriodicTiling/ResidueCoordinates.lean#L12 and Model.lean#L11. Copied definitions under Apache-2.0.

import Mathlib.Data.ZMod.Basic

/-!
# Portable copy of OpenAI's residue-lift vocabulary

Mathlib-only copies of the definitions used by
`OAI.PeriodicTilingThree.exists_rigid_assignment64`, for a platform that does
not have openai/math. The bodies are copied unchanged from openai/math
`fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`:

* `Lattice`: `lean/OAI/Geometry/PeriodicTiling/Model.lean:11`;
* the others: `lean/OAI/Geometry/PeriodicTiling/ResidueCoordinates.lean:12-24, 58-59`.

Copyright OpenAI, Apache-2.0. `Family155M3.Binding` checks that each portable
predicate is definitionally the upstream one.
-/

namespace Family155M3

abbrev Lattice (d : ℕ) := Fin d → ℤ

abbrev Residue3 (m : ℕ) := Fin 3 → ZMod m
abbrev LiftAlphabet := Fin 3 → Fin 5
abbrev LiftAssignment (m : ℕ) := Residue3 m → LiftAlphabet

def residueMod (m : ℕ) (d : Lattice 3) : Residue3 m := fun i => (d i : ZMod m)

def can {m : ℕ} (v : Residue3 m) : Lattice 3 := fun i => ((v i).val : ℤ)

def signed (h : LiftAlphabet) : Lattice 3 := fun i => (h i).val - (2 : ℤ)

def representative (m : ℕ) [NeZero m] (ω : LiftAssignment m)
    (v : Residue3 m) : Lattice 3 :=
  fun i => can v i + (m : ℤ) * signed (ω v) i

def Requested (m : ℕ) (d : Lattice 3) : Prop :=
  (∀ i, |d i| ≤ (m : ℤ)) ∧ ¬ ∀ i, (m : ℤ) ∣ d i

end Family155M3


