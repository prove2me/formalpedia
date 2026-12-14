-- Prove2me | Definitions.hex_ea.hex_25.Def_WSubmissionWeightedGlobalTernaryNativePairedLineage
-- name    : WSubmissionWeightedGlobalTernaryNativePairedLineage
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:01:44.974662+00:00
-- url     : https://prove2.me/theorems/ea259e14-72ce-5757-8c80-d608fd11a76f
-- title:
--   W module Submission.Weighted.Global.TernaryNativePairedLineage
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_e4.hex_97.Def_WSubmissionThreeSumTernaryPairedContraction
import Definitions.hex_d1.hex_b4.Def_WSubmissionWeightedGlobalTernaryNativePairMoments
import Definitions.hex_d8.hex_b3.Def_WSubmissionWeightedGlobalTernaryRepeatedWords
import Definitions.hex_06.hex_07.Def_WSubmissionWeightedGlobalTernaryGoodOutputCatalog
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalNativePairedLineage
open Finset TernaryJointType TernaryCoverLocal TernaryCoverOutputCap
open TernaryOriginalRowMenu TernaryPairedPotential TernaryPairedContraction
open scoped BigOperators
set_option maxHeartbeats 3000000

/-- Every retained physical child record has one original parent record and
one shared map/output/ordered-partition child. Deleting dictionary entries
or wanted records only restricts this injection; equal-valued records are
kept distinct by their physical occurrence IDs. -/
theorem retained_potential_le {p : ℕ} [Fact p.Prime]
    {E P Q : Type*} [Field E] [Algebra (ZMod p) E] [Fintype E]
    [DecidableEq E] [Fintype P] [Fintype Q]
    {Λ L K F : ℕ} {α π : DigitType}
    (ℓ : E→ₗ[ZMod p] ZMod p) (A : P→Matrix (Fin (K+K)) (Fin Λ) ℤ)
    (B : Q→Matrix (Fin (K+K)) (Fin Λ) ℤ)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin L)→ZMod p)
    (seed : E×E) (lineage : Q→P×Child L K F α π)
    (hinj : Function.Injective lineage)
    (hMatrix : ∀ q, B q=A (lineage q).1)
    (hEvent : ∀ q, seed∈menuEvent ℓ (fun i j => (A (lineage q).1 i j : ZMod p))
      (childTarget maps (lineage q).2)) :
    potential B≤nextPotential (α := α) (π := π) ℓ A maps seed := by
  classical
  let weight : P×Child L K F α π→ℕ := fun x =>
    if seed∈menuEvent ℓ (fun i j => (A x.1 i j : ZMod p)) (childTarget maps x.2)
      then minorWeight (A x.1) else 0
  have heach (q : Q) : minorWeight (B q)=weight (lineage q) := by
    simp only [weight,if_pos (hEvent q),hMatrix q]
  unfold potential
  simp_rw [heach]
  calc
    _ = ∑ x∈(univ : Finset Q).image lineage, weight x := by
      rw [sum_image]
      exact fun a ha b hb h => hinj h
    _ ≤ ∑ x : P×Child L K F α π, weight x := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

/-- A literal filter of a finite tuple index never increases its nonnegative
integer paired score. This is the trimming case of the injection theorem. -/
theorem filter_potential_le {P : Type*} [Fintype P] {d Λ : ℕ}
    (A : P→Matrix (Fin d) (Fin Λ) ℤ) (keep : P→Prop) [DecidablePred keep] :
    (∑ q : {q : P // keep q}, minorWeight (A q.val))≤potential A := by
  classical
  unfold potential
  calc
    _ = ∑ q∈(univ : Finset {q : P // keep q}).image Subtype.val, minorWeight (A q) := by
      rw [sum_image]
      exact fun a ha b hb h => Subtype.ext h
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

end ThreeSum.WeightedGlobalNativePairedLineage
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


