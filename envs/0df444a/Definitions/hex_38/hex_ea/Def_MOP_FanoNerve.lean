-- Prove2me | Definitions.hex_38.hex_ea.Def_MOP_FanoNerve
-- name    : MOP_FanoNerve
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:39:53.627504+00:00
-- url     : https://prove2.me/theorems/38eae916-3a5c-5a9d-a02e-0e4f234b65f9

import Mathlib
import Definitions.hex_61.hex_92.Def_MOP_SparseDimensions

open MindUploadOpen.ConvexCodes

namespace MindUploadOpen.ConvexCodes

/-- Codes on seven neurons realized by closed convex sets in `X`. -/
def ClosedCodes (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Set (Finset (Finset (Fin 7))) :=
  {C | ∃ U : Fin 7 → Set X, (∀ i, IsClosed (U i) ∧ Convex ℝ (U i)) ∧
    ∀ s : Finset (Fin 7), s ∈ C ↔ ∃ x : X, ∀ i : Fin 7, x ∈ U i ↔ i ∈ s}

/-- Codes on seven neurons realized by open convex sets in `X`. -/
def OpenCodes (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Set (Finset (Finset (Fin 7))) :=
  {C | ∃ U : Fin 7 → Set X, (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧
    ∀ s : Finset (Fin 7), s ∈ C ↔ ∃ x : X, ∀ i : Fin 7, x ∈ U i ↔ i ∈ s}

end MindUploadOpen.ConvexCodes

namespace MindUploadOpen
namespace FanoNerve

def fanoLines : Finset (Finset (Fin 7)) :=
  { {0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2} }

def fanoPlane : Finset (Finset (Fin 7)) := fanoLines

def fanoNerve : Finset (Finset (Fin 7)) :=
  Finset.univ \ fanoLines

def IsClosedRepresentable (k : ℕ) (C : Finset (Finset (Fin 7))) : Prop :=
  ∃ (X : Type) (h1 : NormedAddCommGroup X) (h2 : NormedSpace ℝ X)
    (_ : @FiniteDimensional ℝ X _ h1.toAddCommGroup h2.toModule) (_ : @Module.finrank ℝ X _ h1.toAddCommGroup.toAddCommMonoid h2.toModule = k),
    C ∈ @ClosedCodes X h1 h2

def IsOpenRepresentable (k : ℕ) (C : Finset (Finset (Fin 7))) : Prop :=
  ∃ (X : Type) (h1 : NormedAddCommGroup X) (h2 : NormedSpace ℝ X)
    (_ : @FiniteDimensional ℝ X _ h1.toAddCommGroup h2.toModule) (_ : @Module.finrank ℝ X _ h1.toAddCommGroup.toAddCommMonoid h2.toModule = k),
    C ∈ @OpenCodes X h1 h2

def IsRepresentable (k : ℕ) (C : Finset (Finset (Fin 7))) : Prop :=
  IsClosedRepresentable k C ∨ IsOpenRepresentable k C

noncomputable def closedDimension (C : Finset (Finset (Fin 7))) : ℕ :=
  sInf {k | IsClosedRepresentable k C}

noncomputable def openDimension (C : Finset (Finset (Fin 7))) : ℕ :=
  sInf {k | IsOpenRepresentable k C}

noncomputable def dimension (C : Finset (Finset (Fin 7))) : ℕ :=
  sInf {k | IsRepresentable k C}

end FanoNerve
end MindUploadOpen


