-- Prove2me | Definitions.hex_fb.hex_f2.Def_Prove2MeUpperLowerLurothInterval_GapPresentation
-- name    : Prove2MeUpperLowerLurothInterval_GapPresentation
-- status  : Definition
-- author  : @もち
-- created : 2026-12-09T10:39:11.906654+00:00
-- url     : https://prove2.me/theorems/fbf2beca-43b1-5b8b-9630-55a1fe2b97ee
-- title:
--   Oriented gap presentation for compact subsets of R
-- statement:
--   A gap presentation of a subset $C \subseteq \mathbb{R}$ with convex hull $[\mathrm{lo}, \mathrm{hi}]$ and lateral thickness bounds $\ell, r$, recording the removed open gaps and their left/right bridges.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 1)

import Mathlib

namespace Prove2MeUpperLowerLurothInterval

structure GapPresentation (C : Set ℝ) (ℓ r : ℝ) where
  lo : ℝ
  hi : ℝ
  hull_le : lo ≤ hi
  subset_hull : C ⊆ Set.Icc lo hi
  lo_mem : lo ∈ C
  hi_mem : hi ∈ C
  gaps : ℕ → ℝ × ℝ
  gap_lt : ∀ n, (gaps n).1 < (gaps n).2
  gap_disjoint : ∀ n, Disjoint (Set.Ioo (gaps n).1 (gaps n).2) C
  gap_endpoints : ∀ n, (gaps n).1 ∈ C ∧ (gaps n).2 ∈ C
  cover_compl : ∀ x ∈ Set.Icc lo hi, x ∉ C → ∃ n, x ∈ Set.Ioo (gaps n).1 (gaps n).2
  lBridge : ℕ → ℝ
  rBridge : ℕ → ℝ
  lBridge_ge : ∀ n, ℓ * ((gaps n).2 - (gaps n).1) ≤ lBridge n
  rBridge_ge : ∀ n, r * ((gaps n).2 - (gaps n).1) ≤ rBridge n
  lBridge_in_hull : ∀ n, lo ≤ (gaps n).1 - lBridge n
  rBridge_in_hull : ∀ n, (gaps n).2 + rBridge n ≤ hi
  lBridge_avoid_earlier : ∀ n m, m ≤ n → Disjoint (Set.Ioo (gaps m).1 (gaps m).2) (Set.Icc ((gaps n).1 - lBridge n) (gaps n).1)
  rBridge_avoid_earlier : ∀ n m, m ≤ n → Disjoint (Set.Ioo (gaps m).1 (gaps m).2) (Set.Icc (gaps n).2 ((gaps n).2 + rBridge n))

end Prove2MeUpperLowerLurothInterval


