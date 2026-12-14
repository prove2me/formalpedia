-- Prove2me | Definitions.hex_de.hex_a9.Def_WSubmissionThreeSumSubsetTransport
-- name    : WSubmissionThreeSumSubsetTransport
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:29:29.768047+00:00
-- url     : https://prove2.me/theorems/dea91ad8-80e1-5030-94ab-be51817cc100
-- title:
--   W module Submission.ThreeSum.SubsetTransport
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_ca.hex_12.Def_WSubmissionThreeSumSubset
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Transporting compact subset transforms across an explicit equivalence -/

namespace ThreeSum.SubsetTransport

open Finset
open scoped BigOperators

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def reindex (e : α ≃ β) (f : Finset α → ℤ) (S : Finset β) : ℤ :=
  f (S.map e.symm.toEmbedding)

@[simp] theorem reindex_map (e : α ≃ β) (f : Finset α → ℤ) (S : Finset α) :
    reindex e f (S.map e.toEmbedding) = f S := by
  unfold reindex
  congr 1
  ext a
  simp

theorem sum_powerset_map (e : α ≃ β) (S : Finset α) (f : Finset β → ℤ) :
    (∑ T ∈ (S.map e.toEmbedding).powerset, f T) =
      ∑ T ∈ S.powerset, f (T.map e.toEmbedding) := by
  simp only [Finset.map_eq_image]
  rw [Finset.powerset_image,Finset.sum_image]
  intro A hA B hB he
  exact (Finset.image_inj e.injective).mp he

theorem zeta_map (e : α ≃ β) (f : Finset α → ℤ) (S : Finset α) :
    Subset.zeta (reindex e f) (S.map e.toEmbedding) = Subset.zeta f S := by
  unfold Subset.zeta
  rw [sum_powerset_map]
  simp only [reindex_map]

theorem mobius_map (e : α ≃ β) (f : Finset α → ℤ) (S : Finset α) :
    Subset.mobius (reindex e f) (S.map e.toEmbedding) = Subset.mobius f S := by
  unfold Subset.mobius
  rw [sum_powerset_map]
  simp only [Finset.card_map,reindex_map]

theorem partialZeta_map (e : α ≃ β) (f : Finset α → ℤ) (processed S : Finset α) :
    Subset.partialZeta (processed.map e.toEmbedding) (reindex e f) (S.map e.toEmbedding) =
      Subset.partialZeta processed f S := by
  unfold Subset.partialZeta
  rw [← Finset.map_inter,sum_powerset_map]
  apply Finset.sum_congr rfl
  intro T hT
  rw [← Finset.map_sdiff,← Finset.map_union,reindex_map]

theorem mobius_partial_product_map (e : α ≃ β) (f g : Finset α → ℤ)
    (processed preL preR Q : Finset α) :
    Subset.mobius (fun S =>
      Subset.partialZeta (processed.map e.toEmbedding) (reindex e f) (preL.map e.toEmbedding ∪ S) *
      Subset.partialZeta (processed.map e.toEmbedding) (reindex e g) (preR.map e.toEmbedding ∪ S))
      (Q.map e.toEmbedding) =
      Subset.mobius (fun S => Subset.partialZeta processed f (preL ∪ S) *
        Subset.partialZeta processed g (preR ∪ S)) Q := by
  unfold Subset.mobius
  rw [sum_powerset_map]
  simp only [← Finset.map_union,partialZeta_map,Finset.card_map]

end ThreeSum.SubsetTransport
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


