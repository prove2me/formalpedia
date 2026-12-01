-- Prove2me | Definitions.hex_6c.hex_01.Def_CollatzR49CyclicProfileCompilerProbe
-- name    : CollatzR49CyclicProfileCompilerProbe
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-30T16:04:01.15315+00:00
-- url     : https://prove2.me/theorems/6c015fe8-a972-5cb6-9d2e-b248b8ead0bb
-- title:
--   Cyclic suffix maximum and trough for a strict run profile
-- statement:
--   The maximum of proper cyclic drift suffixes obeys the cyclic maximum recurrence. A negative total drift gives a trough with zero value for the actual strict run profile.
-- source:
--   https://github.com/xiangyazi24/collatz-frontier/tree/22c8be75233d5394ac964c6aed39a22c125bd958/research/dot/collatz-r49-profile-r1

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_f2.hex_20.Def_CollatzR49PhaseOneCompilerProbeR2

open scoped BigOperators

namespace CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.CyclicProfile

def indexMod {r : ℕ} (hr : 0 < r) (t : ℕ) : Fin r :=
  ⟨t % r, Nat.mod_lt _ hr⟩

theorem mod_add_period (r t : ℕ) : (t + r) % r = t % r := by
  calc
    (t + r) % r = (t % r + r % r) % r := Nat.add_mod t r r
    _ = t % r := by simp

theorem mod_add_reduced_right (r a t : ℕ) :
    (a + t % r) % r = (a + t) % r := by
  calc
    (a + t % r) % r = (a % r + (t % r) % r) % r := Nat.add_mod a (t % r) r
    _ = (a % r + t % r) % r := by rw [Nat.mod_mod]
    _ = (a + t) % r := (Nat.add_mod a t r).symm

theorem index_period {r : ℕ} (hr : 0 < r) (t : ℕ) :
    indexMod hr (t + r) = indexMod hr t := by
  apply Fin.ext
  exact mod_add_period r t

def rotateEquiv {r : ℕ} (hr : 0 < r) (a : ℕ) (ha : a ≤ r) : Fin r ≃ Fin r where
  toFun j := indexMod hr (a + j.val)
  invFun j := indexMod hr (r - a + j.val)
  left_inv j := by
    apply Fin.ext
    change (r - a + (a + j.val) % r) % r = j.val
    rw [mod_add_reduced_right]
    have he : r - a + (a + j.val) = j.val + r := by omega
    rw [he, mod_add_period, Nat.mod_eq_of_lt j.isLt]
  right_inv j := by
    apply Fin.ext
    change (a + (r - a + j.val) % r) % r = j.val
    rw [mod_add_reduced_right]
    have he : a + (r - a + j.val) = j.val + r := by omega
    rw [he, mod_add_period, Nat.mod_eq_of_lt j.isLt]

def succIndex {r : ℕ} (i : Fin r) : Fin r :=
  indexMod (Nat.zero_lt_of_lt i.isLt) (i.val + 1)

def suffixIndex {r : ℕ} (i : Fin r) (m j : ℕ) : Fin r :=
  indexMod (Nat.zero_lt_of_lt i.isLt) (i.val + r - m + j)

-- Shift the actual chronological suffix indices, including the wrap.
theorem suffixIndex_shift {r : ℕ} (i : Fin r) {m : ℕ} (hm : m < r) (j : ℕ) :
    suffixIndex (succIndex i) (m + 1) j = suffixIndex i m j := by
  apply Fin.ext
  change ((i.val + 1) % r + r - (m + 1) + j) % r = (i.val + r - m + j) % r
  by_cases hi : i.val + 1 < r
  · rw [Nat.mod_eq_of_lt hi]
    have harg : i.val + 1 + r - (m + 1) + j = i.val + r - m + j := by omega
    rw [harg]
  · have hlt := i.isLt
    have hwrap : i.val + 1 = r := by omega
    rw [hwrap, Nat.mod_self]
    have harg : i.val + r - m + j = (0 + r - (m + 1) + j) + r := by omega
    rw [harg, mod_add_period]

-- Last index in the length-(m+1) suffix at the successor.
theorem suffixIndex_last {r : ℕ} (i : Fin r) {m : ℕ} (hm : m < r) :
    suffixIndex (succIndex i) (m + 1) m = i := by
  rw [suffixIndex_shift i hm m]
  apply Fin.ext
  change (i.val + r - m + m) % r = i.val
  have harg : i.val + r - m + m = i.val + r := by omega
  rw [harg, mod_add_period, Nat.mod_eq_of_lt i.isLt]

theorem suffixIndex_full {r : ℕ} (hr : 0 < r) (i j : Fin r) :
    suffixIndex i r j.val = rotateEquiv hr i.val i.isLt.le j := by
  apply Fin.ext
  change (i.val + r - r + j.val) % r = (i.val + j.val) % r
  have harg : i.val + r - r + j.val = i.val + j.val := by omega
  rw [harg]

theorem succIndex_as_rotate {r : ℕ} (hr : 0 < r) (j : Fin r) :
    succIndex j = rotateEquiv hr 1 hr j := by
  apply Fin.ext
  change (j.val + 1) % r = (1 + j.val) % r
  rw [Nat.add_comm j.val 1]

noncomputable def suffix {r : ℕ} (d : Fin r → ℝ) (i : Fin r) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, d (suffixIndex i m j)

theorem suffix_zero {r : ℕ} (d : Fin r → ℝ) (i : Fin r) :
    suffix d i 0 = 0 := by
  simp [suffix]

theorem suffix_shift {r : ℕ} (d : Fin r → ℝ) (i : Fin r) {m : ℕ} (hm : m < r) :
    suffix d (succIndex i) (m + 1) = suffix d i m + d i := by
  unfold suffix
  rw [Finset.sum_range_succ, suffixIndex_last i hm]
  apply congrArg (fun z : ℝ => z + d i)
  apply Finset.sum_congr rfl
  intro j _
  rw [suffixIndex_shift i hm j]

theorem suffix_full {r : ℕ} (hr : 0 < r) (d : Fin r → ℝ) (i : Fin r) :
    suffix d i r = ∑ j : Fin r, d j := by
  unfold suffix
  rw [Finset.sum_range]
  exact Fintype.sum_equiv (rotateEquiv hr i.val i.isLt.le)
    (fun j : Fin r => d (suffixIndex i r j.val)) d
    (fun j => congrArg d (suffixIndex_full hr i j))

theorem sum_succIndex {r : ℕ} (hr : 0 < r) (V : Fin r → ℝ) :
    (∑ j : Fin r, V (succIndex j)) = ∑ j : Fin r, V j :=
  Fintype.sum_equiv (rotateEquiv hr 1 hr) (fun j => V (succIndex j)) V
    (fun j => congrArg V (succIndex_as_rotate hr j))

noncomputable def values {r : ℕ} (d : Fin r → ℝ) (i : Fin r) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset (Fin r)).image (fun l => suffix d i l.val)

theorem mem_values {r : ℕ} (d : Fin r → ℝ) (i : Fin r) (z : ℝ) :
    z ∈ values d i ↔ ∃ l : Fin r, suffix d i l.val = z := by
  classical
  simp [values]

theorem values_nonempty {r : ℕ} (d : Fin r → ℝ) (i : Fin r) :
    (values d i).Nonempty :=
  ⟨suffix d i i.val, (mem_values d i _).mpr ⟨i, rfl⟩⟩

noncomputable def value {r : ℕ} (d : Fin r → ℝ) (i : Fin r) : ℝ :=
  (values d i).max' (values_nonempty d i)

theorem value_attained {r : ℕ} (d : Fin r → ℝ) (i : Fin r) :
    ∃ l : Fin r, suffix d i l.val = value d i :=
  (mem_values d i _).mp (Finset.max'_mem _ _)

theorem suffix_le_value {r : ℕ} (d : Fin r → ℝ) (i l : Fin r) :
    suffix d i l.val ≤ value d i :=
  Finset.le_max' _ _ ((mem_values d i _).mpr ⟨l, rfl⟩)

theorem value_nonneg {r : ℕ} (d : Fin r → ℝ) (i : Fin r) :
    0 ≤ value d i := by
  have h := suffix_le_value d i (⟨0, Nat.zero_lt_of_lt i.isLt⟩ : Fin r)
  change suffix d i 0 ≤ value d i at h
  rw [suffix_zero] at h
  exact h

theorem value_step {r : ℕ} (hr : 0 < r) (d : Fin r → ℝ)
    (hneg : (∑ i : Fin r, d i) < 0) (i : Fin r) :
    value d (succIndex i) = max 0 (value d i + d i) := by
  apply le_antisymm
  · obtain ⟨l, hl⟩ := value_attained d (succIndex i)
    rw [← hl]
    by_cases hzero : l.val = 0
    · rw [hzero, suffix_zero]
      exact le_max_left _ _
    · have hlt := l.isLt
      have hm : l.val - 1 < r := by omega
      have hlen : l.val = (l.val - 1) + 1 := by omega
      calc
        suffix d (succIndex i) l.val = suffix d (succIndex i) ((l.val - 1) + 1) :=
          congrArg (suffix d (succIndex i)) hlen
        _ = suffix d i (l.val - 1) + d i := suffix_shift d i hm
        _ ≤ value d i + d i := add_le_add (suffix_le_value d i ⟨l.val - 1, hm⟩) (le_refl (d i))
        _ ≤ max 0 (value d i + d i) := le_max_right _ _
  · apply max_le (value_nonneg d (succIndex i))
    obtain ⟨l, hl⟩ := value_attained d i
    rw [← hl, ← suffix_shift d i l.isLt]
    by_cases hshort : l.val + 1 < r
    · exact suffix_le_value d (succIndex i) ⟨l.val + 1, hshort⟩
    · have hlt := l.isLt
      have hfull : l.val + 1 = r := by omega
      rw [hfull, suffix_full hr d]
      exact hneg.le.trans (value_nonneg d (succIndex i))

theorem value_trough {r : ℕ} (hr : 0 < r) (d : Fin r → ℝ)
    (hneg : (∑ i : Fin r, d i) < 0) : ∃ i, value d i = 0 := by
  by_contra hn
  have hadd (i : Fin r) : value d (succIndex i) = value d i + d i := by
    have h := value_step hr d hneg i
    by_cases h0 : value d i + d i ≤ 0
    · rw [max_eq_left h0] at h
      exact (hn ⟨succIndex i, h⟩).elim
    · rw [max_eq_right (le_of_lt (lt_of_not_ge h0))] at h
      exact h
  have hcancel : (∑ i : Fin r, value d i) =
      (∑ i : Fin r, value d i) + (∑ i : Fin r, d i) := by
    calc
      (∑ i : Fin r, value d i) = (∑ i : Fin r, value d (succIndex i)) :=
        (sum_succIndex hr (value d)).symm
      _ = (∑ i : Fin r, (value d i + d i)) :=
        Finset.sum_congr rfl (fun i _ => hadd i)
      _ = _ := Finset.sum_add_distrib
  linarith only [hneg, hcancel]

theorem value_one (d : Fin 1 → ℝ) (i : Fin 1) : value d i = 0 := by
  obtain ⟨l, hl⟩ := value_attained d i
  have hlt := l.isLt
  have hz : l.val = 0 := by omega
  rw [← hl, hz, suffix_zero]

end CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.CyclicProfile


open scoped BigOperators

namespace CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2
noncomputable def alpha : ℝ := 7 * log2 3 - 11
noncomputable def beta : ℝ := 16 - 10 * log2 3

noncomputable def drift {r : ℕ} (b : Runs r) (i : Fin r) : ℝ :=
  alpha * (b.a i : ℝ) - beta * (b.c i : ℝ)

noncomputable def priorDrift {r : ℕ} (b : Runs r) (i l : Fin r) : ℝ :=
  CyclicProfile.suffix (drift b) i l.val

theorem priorDrift_formula {r : ℕ} (b : Runs r) (i l : Fin r) :
    priorDrift b i l =
      ∑ j ∈ Finset.range l.val,
        drift b ⟨(i.val + r - l.val + j) % r,
          Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :=
  rfl

theorem next_eq_succIndex {r : ℕ} (i : Fin r) : next i = CyclicProfile.succIndex i := by
  apply Fin.ext
  rfl

structure Profile {r : ℕ} (b : Runs r) where
  val : Fin r → ℝ
  nonneg : ∀ i, 0 ≤ val i
  suffix_le : ∀ i l : Fin r, priorDrift b i l ≤ val i
  step : ∀ i, val (next i) = max 0 (val i + drift b i)
  trough : ∃ i, val i = 0

theorem exists_profile {r : ℕ} (hr : 0 < r) (b : Runs r)
    (hneg : (∑ i : Fin r, drift b i) < 0) : Nonempty (Profile b) := by
  refine ⟨⟨CyclicProfile.value (drift b), CyclicProfile.value_nonneg (drift b),
    CyclicProfile.suffix_le_value (drift b), ?_, CyclicProfile.value_trough hr (drift b) hneg⟩⟩
  intro i
  rw [next_eq_succIndex]
  exact CyclicProfile.value_step hr (drift b) hneg i

theorem canonical_profile_one (b : Runs 1) (i : Fin 1) :
    CyclicProfile.value (drift b) i = 0 :=
  CyclicProfile.value_one (drift b) i

end CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

open scoped BigOperators
open CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

#check (exists_profile :
  ∀ {r : ℕ}, 0 < r → ∀ b : Runs r, (∑ i : Fin r, drift b i) < 0 → Nonempty (Profile b))


/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.CyclicProfile.suffixIndex_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.CyclicProfile.suffixIndex_shift

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.CyclicProfile.suffix_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.CyclicProfile.suffix_shift

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.CyclicProfile.suffix_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.CyclicProfile.suffix_full

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.CyclicProfile.value_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.CyclicProfile.value_step

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.CyclicProfile.value_trough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.CyclicProfile.value_trough

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.priorDrift_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.priorDrift_formula

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.next_eq_succIndex' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.next_eq_succIndex

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.exists_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.exists_profile

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.canonical_profile_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.canonical_profile_one


