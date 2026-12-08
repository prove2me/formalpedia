-- Prove2me | Definitions.hex_47.hex_a0.Def_Prove2MeAbelianCoverPowerCycles
-- name    : Prove2MeAbelianCoverPowerCycles
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:30:57.352431+00:00
-- url     : https://prove2.me/theorems/47a03cfc-05d0-51da-ae48-bf518dc1cb8a
-- title:
--   Erdős–Gyárfás power-of-two cycle bound for abelian covers of a subdivided tetrahedron — definitions
-- statement:
--   The cover follows a base edge by adding its voltage in the sheet coordinate. Reversing an edge negates its voltage. A cycle is a closed simple-graph walk with no repeated vertices other than its coincident endpoints.
-- source:
--   Erdős–Gyárfás power-of-two cycle question, abelian voltage-cover theorem in the Solved Conjectures proof, https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-gyarfas-abelian-covers/PROOF.md

import Mathlib

namespace Prove2MeAbelianCoverPowerCycles

def baseEdges : Finset (Fin 5 × Fin 5) :=
  {(0,4),(4,1),(0,2),(0,3),(1,2),(1,3),(2,3)}

def BaseAdjacent (i j : Fin 5) : Prop :=
  i≠j ∧ ((i,j) ∈ baseEdges ∨ (j,i) ∈ baseEdges)

def AntisymmetricVoltage {A : Type*} [AddCommGroup A] (w : Fin 5 → Fin 5 → A) : Prop :=
  ∀ i j, w j i = -w i j

def cover {A : Type*} [AddCommGroup A] (w : Fin 5 → Fin 5 → A)
    (hw : AntisymmetricVoltage w) : SimpleGraph (Fin 5 × A) where
  Adj x y := BaseAdjacent x.1 y.1 ∧ y.2 = x.2+w x.1 y.1
  symm := ⟨by
    intro x y h
    refine ⟨⟨Ne.symm h.1.1,h.1.2.symm⟩,?_⟩
    rw [h.2,hw x.1 y.1]
    simp [add_assoc]⟩
  loopless := ⟨fun x h => h.1.1 rfl⟩

end Prove2MeAbelianCoverPowerCycles


