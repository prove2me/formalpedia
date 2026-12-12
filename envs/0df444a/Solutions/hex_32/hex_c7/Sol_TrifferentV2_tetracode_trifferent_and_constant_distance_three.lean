-- Prove2me | solution 1 for TrifferentV2.tetracode_trifferent_and_constant_distance_three
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:34:01.5747+00:00
-- url     : https://prove2.me/submissions/8d482427-542b-4c88-8a86-a61e9243bc18

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution :
    IsTrifferentCode 4 tetracode ∧
    tetracode.length = 9 ∧
    (∀ x ∈ tetracode, ∀ y ∈ tetracode, x ≠ y → hammingDist x y = 3) ∧
    (∀ x ∈ tetracode, ∀ y ∈ tetracode, ∀ z ∈ tetracode,
      trifferentAt x y z = true ↔ (x ≠ y ∧ y ≠ z ∧ x ≠ z)) ∧
    countZeroBoxes 4 tetracode = 9 ∧
    countSingleBoxes 4 tetracode = 0 ∧
    countDoubleBoxes 4 tetracode = 72 := by
  have hnd : tetracode.Nodup := by decide
  have hlen : ∀ x ∈ tetracode, x.length = 4 := by decide
  have hdist : ∀ x ∈ tetracode, ∀ y ∈ tetracode, x ≠ y → hammingDist x y = 3 := by decide
  have hiff : ∀ x ∈ tetracode, ∀ y ∈ tetracode, ∀ z ∈ tetracode,
      trifferentAt x y z = true ↔ (x ≠ y ∧ y ≠ z ∧ x ≠ z) := by decide
  have htr : ∀ x ∈ tetracode, ∀ y ∈ tetracode, ∀ z ∈ tetracode,
      x ≠ y → y ≠ z → x ≠ z → trifferentAt x y z = true :=
    fun x hx y hy z hz h1 h2 h3 => (hiff x hx y hy z hz).mpr ⟨h1, h2, h3⟩
  exact ⟨⟨hnd, hlen, htr⟩, rfl, hdist, hiff, rfl, rfl, rfl⟩
