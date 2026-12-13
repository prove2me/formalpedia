-- Prove2me | Definitions.hex_4e.hex_af.Def_WSubmissionWeightedAddresses
-- name    : WSubmissionWeightedAddresses
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:15:49.660704+00:00
-- url     : https://prove2.me/theorems/4eaf0c67-19d6-51c1-bd00-6a56ac293873
-- title:
--   W module Submission.Weighted.Addresses
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_c5.hex_c8.Def_WSubmissionThreeSumTernaryAddresses
import Definitions.hex_da.hex_1a.Def_WSubmissionWeightedEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from c0ldzy17/Joshua Wharton, proof-factory/3sum-bound,
commit 8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Local change: cache digit costs (0,1705524319087108937388754,3413539902549447179746664); ordinary algebraic rank unchanged.
-/

/-!
# Sorted canonical two-bit addresses for the compressed ternary bank

Each trit is encoded as `0`, `1`, or `11`.  The address width is twice the
number of trits, but only valid bank words are enumerated.  This permits the
existing verified bit routines to manipulate the addresses without scanning
the ambient Boolean cube.
-/

namespace ThreeSum.WeightedAddresses

open ThreeSum.WeightedEnumeration

def digitCode (d : ℕ) : ℕ := if d = 2 then 3 else d

def code : List ℕ → ℕ
  | [] => 0
  | d :: xs => digitCode d * 4 ^ xs.length + code xs

def codes : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | n + 1, t => (digits t).flatMap fun d =>
      (codes n (t - digitCost d)).map (fun a => digitCode d * 4 ^ n + a)

theorem digitCode_le {d : ℕ} (hd : d < 3) : digitCode d ≤ 3 := by
  unfold digitCode
  split <;> omega

theorem digitCode_strict {d e : ℕ} (hd : d < 3) (he : e < 3) (hde : d < e) :
    digitCode d < digitCode e := by
  interval_cases d <;> interval_cases e <;> norm_num [digitCode] at *

theorem code_lt (xs : List ℕ) (h : ∀ d ∈ xs, d < 3) : code xs < 4 ^ xs.length := by
  induction xs with
  | nil => simp [code]
  | cons d xs ih =>
    have hd := digitCode_le (h d (by simp))
    have hx := ih (fun e he => h e (by simp [he]))
    have hp : 0 < 4 ^ xs.length := by positivity
    simp only [code, List.length_cons, pow_succ]
    nlinarith

theorem codes_eq_map (n t : ℕ) : codes n t = (words n t).map code := by
  induction n generalizing t with
  | zero => simp [codes, words, code]
  | succ n ih =>
    simp only [codes, words, List.map_flatMap]
    congr 1
    funext d
    rw [ih]
    simp only [List.map_map]
    apply List.map_congr_left
    intro xs hx
    have hlen := ((mem_words n (t - digitCost d) xs).mp hx).1
    simp [code, hlen]

@[simp] theorem codes_length (n t : ℕ) : (codes n t).length = (words n t).length := by
  simp [codes_eq_map]

theorem mem_codes_lt {n t a : ℕ} (ha : a ∈ codes n t) : a < 4 ^ n := by
  rw [codes_eq_map] at ha
  obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hlen, hall, _⟩ := (mem_words n t xs).mp hx
  simpa [hlen] using code_lt xs hall

theorem codes_strictly_sorted (n t : ℕ) : (codes n t).Pairwise (· < ·) := by
  induction n generalizing t with
  | zero => simp [codes]
  | succ n ih =>
    rw [codes, List.pairwise_flatMap]
    constructor
    · intro d hd
      rw [List.pairwise_map]
      exact (ih (t - digitCost d)).imp (fun h => Nat.add_lt_add_left h _)
    · have hdigits : (digits t).Pairwise (· < ·) :=
        List.pairwise_lt_range.filter _
      apply hdigits.imp_of_mem
      intro d e hd he hde a ha b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      have hd3 := (mem_digits.mp hd).1
      have he3 := (mem_digits.mp he).1
      have hdc := digitCode_strict hd3 he3 hde
      have hx4 := mem_codes_lt hx
      have hp : 0 < 4 ^ n := by positivity
      nlinarith

theorem codes_nodup (n t : ℕ) : (codes n t).Nodup :=
  (codes_strictly_sorted n t).imp (fun h => Nat.ne_of_lt h)

theorem visits_le_codes (n t : ℕ) : visits n t ≤ (n + 1) * (codes n t).length := by
  simpa only [codes_length] using visits_le n t

theorem code_eq_original (xs : List ℕ) : code xs = ThreeSum.TernaryAddresses.code xs := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    simp [code,ThreeSum.TernaryAddresses.code,digitCode,ThreeSum.TernaryAddresses.digitCode,ih]
end ThreeSum.WeightedAddresses
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


