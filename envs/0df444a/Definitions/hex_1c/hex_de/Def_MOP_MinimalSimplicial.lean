-- Prove2me | Definitions.hex_1c.hex_de.Def_MOP_MinimalSimplicial
-- name    : MOP_MinimalSimplicial
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:08:37.353464+00:00
-- url     : https://prove2.me/theorems/1cde25da-b5ee-5c88-962b-106ed16a2d95
-- title:
--   Isomorphism of neural codes and minimality of an upper simplicial complex
-- statement:
--   Code isomorphism is defined as a bijection such that both the map and its inverse are morphisms. A simplicial complex K containing the empty set is defined to be a minimal simplicial complex above a code C if K has C as a minor and every simplicial complex L with C ≤ L ≤ K is isomorphic to K.
-- source:
--   R. Amzi Jeffs, Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes, PhD thesis, University of Washington (2021), https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf . Definition 3.1.1 for isomorphism; Definitions 4.1.1, 4.3.1 and 4.3.2 for the minor poset; Question 7.2.2 for minimality among simplicial complexes above C. Minimality is in the minor preorder modulo code isomorphism, not inclusion, vertex count, or dimension.

import Definitions.hex_bd.hex_83.Def_MOP_SimplicialLift

noncomputable section

namespace MindUploadOpen.MinimalSimplicial

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift

def CodeIsomorphic {n m : ℕ} (C : Code n) (D : Code m) : Prop :=
  ∃ e : C ≃ D,
    IsMorphism C D (fun c => e c) ∧
    IsMorphism D C (fun d => e.symm d)

def IsMinimalSimplicialAbove {n m : ℕ} (C : Code n) (K : Code m) : Prop :=
  ∅ ∈ K ∧ IsSimplicial K ∧ IsMinor C K ∧
    ∀ (k : ℕ) (L : Code k), ∅ ∈ L → IsSimplicial L →
      IsMinor C L → IsMinor L K → CodeIsomorphic L K

end MindUploadOpen.MinimalSimplicial


