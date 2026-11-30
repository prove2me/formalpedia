-- Prove2me | Definitions.hex_c8.hex_98.Def_SourceProof_ca162e55bd243790f6531037
-- name    : SourceProof_ca162e55bd243790f6531037
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:06:58.015172+00:00
-- url     : https://prove2.me/theorems/c898d41f-5f71-5613-a449-587cdb176b85
-- title:
--   Source proof: is Compact System closed Compact Cylinders
-- statement:
--   This module preserves the source proof of is Compact System closed Compact Cylinders in the Kolmogorov Extension development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/Constructions/ClosedCompactCylinders.lean#L99-L136

import Definitions.hex_d7.hex_4d.Def_SourceProof_0bae121aa83deed3345f55fa

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Peter Pfaffelhuber
-/

/-!
# Kolmogorov extension theorem

Given a projective family of finite measures `P J` on the finite products `Π j : J, α j`, we
construct its projective limit, a measure on `Π i, α i`, when the spaces `α i` are
second-countable and completely pseudo-metrizable (for example Polish spaces).

## Main definitions

* `projectiveLimit P hP`: the projective limit of a projective family of finite measures.

## Main statements

* `projectiveFamilyContent_iUnion_eq_tsum_of_innerRegular`: the content `projectiveFamilyContent hP`
  is σ-additive if the measures `P J` are inner regular with respect to compact closed sets.
* `isProjectiveLimit_projectiveLimit`: **Kolmogorov extension theorem**, `projectiveLimit P hP` is
  the projective limit of `P`.
-/

@[expose] public section

namespace MeasureTheory
section P2MCompactCylinderHelper
open Set
variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

variable (X) in

theorem _root_.Prove2MeSourceProof.h_ca162e55bd243790f6531037 : IsCompactSystem (closedCompactCylinders X) := by
  refine IsCompactSystem.of_nonempty_iInter fun C hC h_nonempty ↦ ?_
  classical
  let J n := closedCompactCylinders.finset (hC n)
  let K n := closedCompactCylinders.set (hC n)
  have hC_eq n : C n = cylinder (J n) (K n) := closedCompactCylinders.eq_cylinder (hC n)
  have hC_closed n : IsClosed (C n) := _root_.Prove2MeSourceProof.h_0bae121aa83deed3345f55fa (hC n)
  choose y hy using h_nonempty
  -- `T i` is the projection on coordinate `i` of the base of the first cylinder that depends on
  -- `i`. The points of the finite intersections can be modified to belong to the compact `pi T`.
  let T i : Set (X i) :=
    if h : ∃ n, i ∈ J n then (fun x ↦ x ⟨i, Nat.find_spec h⟩) '' K (Nat.find h) else {y 0 i}
  have hT_compact i : IsCompact (T i) := by
    simp only [T]
    split_ifs with h
    · exact (closedCompactCylinders.isCompact (hC _)).image (continuous_apply _)
    · exact isCompact_singleton
  have h_mem_T {i} (h : ∃ n, i ∈ J n) {x} (hx : x ∈ C (Nat.find h)) : x i ∈ T i := by
    simp only [T, h, ↓reduceDIte]
    rw [hC_eq, mem_cylinder] at hx
    exact ⟨_, hx, rfl⟩
  refine ((isCompact_univ_pi hT_compact).inter_iInter_nonempty C hC_closed fun u ↦ ?_).mono
    inter_subset_right
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ∈ u, n ≤ N := ⟨u.sup id, fun n hn ↦ Finset.le_sup (f := id) hn⟩
  let z : Π i, X i := fun i ↦ if ∃ n ≤ N, i ∈ J n then y N i
    else if h : ∃ n, i ∈ J n then y (Nat.find h) i else y 0 i
  refine ⟨z, fun i _ ↦ ?_, mem_iInter₂.mpr fun n hn ↦ ?_⟩
  · simp only [z]
    split_ifs with h₁ h₂
    · obtain ⟨n, hnN, hn⟩ := h₁
      exact h_mem_T ⟨n, hn⟩ (mem_dissipate.mp (hy N) _ ((Nat.find_min' _ hn).trans hnN))
    · exact h_mem_T h₂ (mem_dissipate.mp (hy _) _ le_rfl)
    · simp [T, h₂]
  · have : (J n).restrict z = (J n).restrict (y N) := by ext; simp [z]; grind
    rw [hC_eq, mem_cylinder, this, ← mem_cylinder, ← hC_eq]
    exact mem_dissipate.mp (hy N) _ (hN n hn)
end P2MCompactCylinderHelper
end MeasureTheory

open Set

open scoped ENNReal Function

namespace MeasureTheory

variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ J : Finset ι, Measure (Π j : J, α j)}

section InnerRegular

variable [∀ i, TopologicalSpace (α i)] [∀ i, OpensMeasurableSpace (α i)]
  [∀ i, SecondCountableTopology (α i)] [∀ I, IsFiniteMeasure (P I)]

end InnerRegular

section CompletelyPseudoMetrizable

variable [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
  [∀ i, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (α i)] [∀ i, BorelSpace (α i)]
  [∀ I, IsFiniteMeasure (P I)]

end CompletelyPseudoMetrizable

end MeasureTheory


