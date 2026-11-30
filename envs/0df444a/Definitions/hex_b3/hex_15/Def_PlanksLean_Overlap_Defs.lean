-- Prove2me | Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
-- name    : PlanksLean_Overlap_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:04:15.303669+00:00
-- url     : https://prove2.me/theorems/b3158103-86fd-5fde-8f55-cdecd67ba5bb
-- title:
--   Defs
-- statement:
--   Definitions and structural lemmas for Defs, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Defs.lean

module
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
namespace Annulus
def IsDeep (P : Plank) : Prop := |P.mid| ≤ 3 / 4 * kRho
def IsCentral (P : Plank) : Prop := |P.mid| ≤ 7 / 100 * kRho
def CrossIn (P Q : Plank) (R : ℝ) : Prop :=
  P.ang Q ≠ 0 ∧ ∃ x : Plane, ‖x‖ ≤ R ∧ x ∈ P.centerLine ∧ x ∈ Q.centerLine
def chord (P : Plank) : Set Plane := P.centerLine ∩ closedBall 0 kRho
def hull (P Q : Plank) : Set Plane := convexHull ℝ (chord P ∪ chord Q)
section Family
variable {ι : Type*} [Fintype ι]
def EqualWidth (P : ι → Plank) (w : ℝ) : Prop := ∀ i, (P i).width = w
def AngleSep (P : ι → Plank) (w : ℝ) : Prop :=
  ∀ i j, (P i).ang (P j) ≠ 0 → kA * w ≤ kRho * (P i).ang (P j)
def IsCandidate (P : ι → Plank) (i j : ι) : Prop :=
  i ≠ j ∧ IsCentral (P i) ∧ IsDeep (P j) ∧ CrossIn (P i) (P j) kRho
def nbhdFam (P : ι → Plank) (i j : ι) : Set ι :=
  {k | min ((P k).ang (P i)) ((P k).ang (P j)) < 2 * (P i).ang (P j)}
def IsRemovable (P : ι → Plank) (i j : ι) : Prop :=
  IsCandidate P i j ∧
    ENNReal.ofReal kTau * volume (hull (P i) (P j)) ≤
      volume (hull (P i) (P j) ∩ ⋃ k ∈ nbhdFam P i j, (P k).carrier)
open Classical in
/-- The set of indices removed by a family of pairs. -/
def removedSet (pairs : Finset (ι × ι)) : Finset ι := pairs.biUnion fun p => {p.1, p.2}
structure IsPruning (P : ι → Plank) (pairs : Finset (ι × ι)) : Prop where
  removable : ∀ p ∈ pairs, IsRemovable P p.1 p.2
  disjoint : (pairs : Set (ι × ι)).PairwiseDisjoint fun p => ({p.1, p.2} : Set ι)
structure IsFinalPruning (P : ι → Plank) (pairs : Finset (ι × ι)) : Prop
    extends IsPruning P pairs where
  final : ∀ i j, i ∉ removedSet pairs → j ∉ removedSet pairs → ¬ IsRemovable P i j
def finalHole (P : ι → Plank) (pairs : Finset (ι × ι)) : Set Plane :=
  ball 0 1 \ ⋃ (i) (_ : i ∉ removedSet pairs), (P i).carrier
def IsDenseDisk (P : ι → Plank) (δ : ℝ) (c : Plane) (t : ℝ) : Prop :=
  0 < t ∧ ball c t ⊆ unitDisk ∧
    ENNReal.ofReal δ * volume (ball c t) < ∫⁻ x in ball c t, ((countF P x : ℝ≥0∞) - 1)
def denseRegion (P : ι → Plank) (δ : ℝ) : Set Plane :=
  ⋃ (c : Plane) (t : ℝ) (_ : IsDenseDisk P δ c t), ball c t
end Family
end Annulus
end


