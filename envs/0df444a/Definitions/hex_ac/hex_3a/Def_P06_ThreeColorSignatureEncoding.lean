-- Prove2me | Definitions.hex_ac.hex_3a.Def_P06_ThreeColorSignatureEncoding
-- name    : P06_ThreeColorSignatureEncoding
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T08:36:51.391132+00:00
-- url     : https://prove2.me/theorems/ac3a39ea-3f09-5fc2-9e0c-981d000c9461
-- title:
--   Three-coloring encoded by an all-negative binary core and positive triples
-- statement:
--   For a vertex relation, Boolean positions indexed by a vertex and one of three colors satisfy a negative binary core when adjacent vertices cannot share a selected color, and satisfy positive triples when every vertex selects at least one color. Pairwise position compatibility is satisfiability of the core with both positions set to true.
-- source:
--   P06 conflict-signature research record, 2026-12-18. Graph coloring and its standard Boolean encoding are classical; no literature originality claim.

import Mathlib.Data.Finset.Basic

namespace ThreeColorEncoding

def NegativeCoreSat {V : Type*} (adj : V → V → Prop)
    (x : V → Fin 3 → Bool) : Prop :=
  ∀ ⦃v w c⦄, adj v w → ¬ (x v c = true ∧ x w c = true)

def ThreeLiteralSat {V : Type*} (x : V → Fin 3 → Bool) : Prop :=
  ∀ v, ∃ c, x v c = true

def EncodedFormulaSat {V : Type*} (adj : V → V → Prop) : Prop :=
  ∃ x : V → Fin 3 → Bool, NegativeCoreSat adj x ∧ ThreeLiteralSat x

def ProperColoring {V : Type*} (adj : V → V → Prop)
    (color : V → Fin 3) : Prop :=
  ∀ ⦃v w⦄, adj v w → color v ≠ color w

def ConflictSignature {V : Type*} (adj : V → V → Prop)
    (v : V) (c : Fin 3) : V → Fin 3 → Prop :=
  fun w d => adj v w ∧ c = d

def PositivePositionsCompatible {V : Type*} (adj : V → V → Prop)
    (v w : V) (c d : Fin 3) : Prop :=
  ∃ x : V → Fin 3 → Bool,
    NegativeCoreSat adj x ∧ x v c = true ∧ x w d = true

end ThreeColorEncoding


