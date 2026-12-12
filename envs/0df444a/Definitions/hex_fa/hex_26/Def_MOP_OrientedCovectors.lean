-- Prove2me | Definitions.hex_fa.hex_26.Def_MOP_OrientedCovectors
-- name    : MOP_OrientedCovectors
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:55:25.808908+00:00
-- url     : https://prove2.me/theorems/fa262bb5-9238-50fc-9e86-1d06060ead01
-- title:
--   Covector axioms of oriented matroids and the positive activity code
-- statement:
--   Defines composition of three-valued sign vectors, the separator set, the four axioms of zero, sign reversal, composition, and strong elimination, the activity code obtained from the positive components of all covectors, the sign of a real number, and the covector family obtained from real linear forms.
-- source:
--   Alexander Kunin, Caitlin Lienkaemper, and Zvi Rosen, Oriented Matroids and Combinatorial Neural Codes, arXiv:2002.03542v2 (10 November 2022), https://arxiv.org/html/2002.03542v2 ; Combinatorial Theory 3(1) (2023), #14, https://doi.org/10.5070/C63160427 . Definition 2.1, Example 2.2, Section 2.3 and Observation 2.5. All covectors, not only topes, are used. No acyclicity, loopless, uniformity or rank restriction is added. Fin n includes n=0. The linear family also permits zero forms, which give empty positive halfspaces (loops).

import Definitions.hex_c8.hex_b0.Def_MOP_LocalMinor
import Definitions.hex_cf.hex_0f.Def_MOP_ShellableBalls
import Mathlib.Data.Sign.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Homotopy.Contractible

noncomputable section

namespace MindUploadOpen.OrientedCovectors

open MindUploadOpen.ConvexCodes

def composition {n : ℕ} (X Y : Fin n → SignType) : Fin n → SignType :=
  fun i => if X i = 0 then Y i else X i

def separator {n : ℕ} (X Y : Fin n → SignType) : Finset (Fin n) :=
  Finset.univ.filter (fun i => X i = -Y i ∧ X i ≠ 0)

def CovectorAxioms {n : ℕ} (L : Set (Fin n → SignType)) : Prop :=
  (fun _ => (0 : SignType)) ∈ L ∧
  (∀ X ∈ L, (fun i => -X i) ∈ L) ∧
  (∀ X ∈ L, ∀ Y ∈ L, composition X Y ∈ L) ∧
  (∀ X ∈ L, ∀ Y ∈ L, ∀ e ∈ separator X Y,
    ∃ Z ∈ L, Z e = 0 ∧
      ∀ f, f ∉ separator X Y →
        Z f = composition X Y f ∧ Z f = composition Y X f)

def positiveCode {n : ℕ} (L : Set (Fin n → SignType)) : Code n :=
  {s | ∃ X ∈ L, s = Finset.univ.filter (fun i => X i = SignType.pos)}

def realSign (x : ℝ) : SignType :=
  if x < 0 then SignType.neg else if 0 < x then SignType.pos else 0

def linearCovectors {n d : ℕ}
    (A : Fin n → ((Fin d → ℝ) →ₗ[ℝ] ℝ)) : Set (Fin n → SignType) :=
  {X | ∃ x : Fin d → ℝ, ∀ i, X i = realSign (A i x)}

end MindUploadOpen.OrientedCovectors


