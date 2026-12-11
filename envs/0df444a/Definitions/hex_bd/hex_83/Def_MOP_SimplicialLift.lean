-- Prove2me | Definitions.hex_bd.hex_83.Def_MOP_SimplicialLift
-- name    : MOP_SimplicialLift
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:35:25.635605+00:00
-- url     : https://prove2.me/theorems/bd83f71d-c33a-52aa-bb03-6e9fe219ea55

import Definitions.hex_61.hex_92.Def_MOP_SparseDimensions

noncomputable section

namespace MindUploadOpen.SimplicialLift

open MindUploadOpen.ConvexCodes

def Trunk {n : ℕ} (C : Code n) (s : Finset (Fin n)) : Set C :=
  {c | s ⊆ c.val}

def ProperTrunk {n : ℕ} (C : Code n) (T : Set C) : Prop :=
  (T = ∅ ∨ ∃ s : Finset (Fin n), T = Trunk C s) ∧ T ≠ Set.univ

def IsMorphism {n m : ℕ} (C : Code n) (D : Code m) (f : C → D) : Prop :=
  ∀ T : Set D, ProperTrunk D T → ProperTrunk C (f ⁻¹' T)

def IsMinor {n m : ℕ} (C : Code n) (D : Code m) : Prop :=
  ∃ f : D → C, IsMorphism D C f ∧ Function.Surjective f

def IsSimplicial {n : ℕ} (C : Code n) : Prop :=
  ∀ s ∈ C, ∀ t : Finset (Fin n), t ⊆ s → t ∈ C

def OpenDimExactly (n d : ℕ) (C : Code n) : Prop :=
  OpenConvexIn n d C ∧ ∀ e : ℕ, e < d → ¬ OpenConvexIn n e C

end MindUploadOpen.SimplicialLift


