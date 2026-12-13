-- Prove2me | Definitions.hex_f0.hex_0c.Def_DSubmissionAdaptiveNativeAdaptiveRectangleLedger
-- name    : DSubmissionAdaptiveNativeAdaptiveRectangleLedger
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:46:07.979192+00:00
-- url     : https://prove2.me/theorems/f00cf9c8-08a8-515a-b58e-3a1ba3b7d6ed
-- title:
--   D module Submission.AdaptiveNative.AdaptiveRectangleLedger
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Mathlib

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Charge the unary axis schedule of the growing rectangle pencil

The trace follows the physical schedule. An entry is a list of axes for
one row side, each used once on each of the two physical halves.
-/

namespace AdaptiveDFT.AdaptiveRectangleLedger

open Finset
open scoped BigOperators

structure FreeRectangle where
  source : List ℕ
  destination : List ℕ

def axes (start count : ℕ) : List ℕ :=
  (List.range count).map (start + ·)

def chargedQuery (m d query : ℕ) : List (List ℕ) :=
  [[query], axes m (d - 1)]

def separateFree (m : ℕ) (rect : FreeRectangle) : List (List ℕ) :=
  (rect.source ++ rect.destination).map (axes m)

def freeUses (m : ℕ) (rect : FreeRectangle) : ℕ :=
  ((separateFree m rect).map List.length).sum

def chargedUses (m d : ℕ) : ℕ :=
  ((List.range m).map fun j => ((chargedQuery m d j).map List.length).sum).sum

/-- The separately read out trace. The actual parameter selector may
choose the shared readout if it uses fewer equally sized unary calls. -/
def separateUses (m d charged : ℕ) (free : List FreeRectangle) : ℕ :=
  2 * (charged * chargedUses m d + (free.map (freeUses m)).sum)

def chosenUses (separate shared : ℕ) : ℕ := min separate shared

theorem axes_length (start count : ℕ) : (axes start count).length = count := by
  simp [axes]

theorem chargedUses_eq (m : ℕ) {d : ℕ} (hd : 0 < d) :
    chargedUses m d = m * d := by
  have h : 1 + (d - 1) = d := by omega
  simp [chargedUses, chargedQuery, axes_length, h]

theorem sum_list_le_length {l : List ℕ} {d : ℕ} (h : ∀ x ∈ l, x ≤ d) :
    l.sum ≤ d * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have ht := ih fun y hy => h y (by simp [hy])
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem freeUses_le (m d : ℕ) (rect : FreeRectangle)
    (h : ∀ x ∈ rect.source ++ rect.destination, x ≤ d) :
    freeUses m rect ≤ d * (rect.source.length + rect.destination.length) := by
  have hl := sum_list_le_length h
  simpa [freeUses, separateFree, Function.comp_def, axes_length, List.length_append]
    using hl

def incidences (free : List FreeRectangle) : ℕ :=
  (free.map fun rect => rect.source.length + rect.destination.length).sum

theorem freeTotal_le (m d : ℕ) (free : List FreeRectangle)
    (h : ∀ rect ∈ free, ∀ x ∈ rect.source ++ rect.destination, x ≤ d) :
    (free.map (freeUses m)).sum ≤ d * incidences free := by
  induction free with
  | nil => simp [incidences]
  | cons rect rest ih =>
    have hr := freeUses_le m d rect (h rect (by simp))
    have hs := ih fun r hr => h r (by simp [hr])
    simp only [List.map_cons, List.sum_cons, incidences] at hs ⊢
    rw [Nat.mul_add]
    exact add_le_add hr hs

/-! # Exact incidence bounds for the compact key enumeration -/

def keyCount (b level : ℕ) : ℕ := if level = 0 then 2 ^ b else 2 ^ level
def keyExtent (b level : ℕ) : ℕ := if level = 0 then 1 else 2 ^ (b - level)

/-- All one-letter keys, including equality keys and each differing-bit
level, contribute the same total membership at each level. -/
theorem letter_incidence (b : ℕ) :
    (∑ level ∈ range (b + 1), keyCount b level * keyExtent b level) =
      2 ^ b * (1 + b) := by
  calc
    _ = ∑ _ ∈ range (b + 1), 2 ^ b := by
      apply sum_congr rfl
      intro j hj
      have hle : j ≤ b := Nat.le_of_lt_succ (mem_range.mp hj)
      by_cases h : j = 0
      · simp [keyCount, keyExtent, h]
      · simp [keyCount, keyExtent, h, ← pow_add, Nat.add_sub_of_le hle]
    _ = _ := by simp [mul_comm, add_comm]

/-- Cartesian key incidence, before dropping the even-distance keys. -/
def cartesianIncidence (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | L + 1 => ∑ level ∈ range (b + 1),
      (keyCount b level * keyExtent b level) * cartesianIncidence b L

theorem cartesianIncidence_eq (b L : ℕ) :
    cartesianIncidence b L = (2 ^ b) ^ L * (1 + b) ^ L := by
  induction L with
  | zero => simp [cartesianIncidence]
  | succ L ih =>
    rw [cartesianIncidence, ← sum_mul, letter_incidence, ih]
    simp only [pow_succ]
    ac_rfl

/-- Number of charged rectangle keys before any zero-weight omissions. -/
def chargedKeyCount (q L : ℕ) : ℕ :=
  ∑ j ∈ range (L / 2 + 1), L.choose j * q ^ j

theorem chargedKeyCount_le (q L : ℕ) (hq : 0 < q) :
    chargedKeyCount q L ≤ 2 ^ L * q ^ (L / 2) := by
  have hsum : (∑ j ∈ range (L / 2 + 1), L.choose j) ≤ 2 ^ L := by
    rw [← Nat.sum_range_choose]
    apply sum_le_sum_of_subset (range_mono (by omega))
  calc
    _ ≤ ∑ j ∈ range (L / 2 + 1), L.choose j * q ^ (L / 2) := by
      apply sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hq (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ * q ^ (L / 2) := by rw [sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hsum

/-- The PR 223 row-volume bound for an executable schedule with charged
keys and free endpoint incidence certified by its rectangle enumerator.
The result bounds the chosen trace even when it uses shared readout. -/
theorem chosenUses_le (m b L d charged : ℕ) (hd : 0 < d)
    (free : List FreeRectangle) (shared : ℕ)
    (hcharged : charged ≤ chargedKeyCount (2 ^ b) L)
    (hfree : incidences free ≤ 2 * cartesianIncidence b L)
    (hbound : ∀ rect ∈ free, ∀ x ∈ rect.source ++ rect.destination, x ≤ d)
    (hcover : m ≤ (2 ^ b) ^ (L - L / 2)) :
    chosenUses (separateUses m d charged free) shared ≤
      (2 ^ b) ^ L * (2 * d * (2 * (1 + b) ^ L + 2 ^ L)) := by
  let q : ℕ := 2 ^ b
  let W : ℕ := q ^ L
  have hc := hcharged.trans (chargedKeyCount_le _ _ (by positivity))
  have hmc : charged * m ≤ W * 2 ^ L := by
    have hsum : L / 2 + (L - L / 2) = L := by omega
    calc
      _ ≤ (2 ^ L * q ^ (L / 2)) * q ^ (L - L / 2) :=
        Nat.mul_le_mul hc hcover
      _ = _ := by
        dsimp [W]
        rw [mul_assoc, ← pow_add, hsum, mul_comm]
  have hf : (free.map (freeUses m)).sum ≤ d * (2 * (W * (1 + b) ^ L)) := by
    apply (freeTotal_le m d free hbound).trans
    apply Nat.mul_le_mul_left
    simpa [cartesianIncidence_eq, W, q] using hfree
  have hcharg : charged * (m * d) ≤ (W * 2 ^ L) * d := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hmc
  calc
    _ ≤ separateUses m d charged free := min_le_left _ _
    _ ≤ 2 * ((W * 2 ^ L) * d + d * (2 * (W * (1 + b) ^ L))) := by
      rw [separateUses, chargedUses_eq _ hd]
      exact Nat.mul_le_mul_left _ (add_le_add hcharg hf)
    _ = _ := by dsimp [W, q]; ring

/-- Normalize any actual row-use bound by the child and parent widths.
One use processes a whole physical row, so its normalized charge is the
square-root ratio. This also covers the exact k+1 convention at f=1. -/
theorem normalizedAxis_le {k f m pencils : ℕ} (hf : 0 < f)
    (hpack : 2 * m * f ≤ k) (hcount : (pencils : ℝ) ≤ 16 * Real.sqrt (m : ℝ))
    {uses budget : ℝ} (hu : 0 ≤ uses) (huses : uses ≤ budget) :
    (pencils : ℝ) * uses * Real.sqrt (((f : ℝ) + 1) / ((k : ℝ) + 1)) ≤ 16 * budget := by
  have hm : m * (f + 1) ≤ k + 1 := by
    calc
      _ ≤ m * (2 * f) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * m * f := by ring
      _ ≤ _ := hpack.trans (Nat.le_succ _)
  have hmass : (m : ℝ) * ((f : ℝ) + 1) ≤ (k : ℝ) + 1 := by exact_mod_cast hm
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hratio : Real.sqrt (m : ℝ) *
      Real.sqrt (((f : ℝ) + 1) / ((k : ℝ) + 1)) ≤ 1 := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg m), ← mul_div_assoc]
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt ((div_le_one hpos).mpr hmass))
  have hs : 0 ≤ Real.sqrt (((f : ℝ) + 1) / ((k : ℝ) + 1)) := Real.sqrt_nonneg _
  calc
    _ ≤ (16 * Real.sqrt (m : ℝ)) * uses *
        Real.sqrt (((f : ℝ) + 1) / ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount hu) hs
    _ = (16 * uses) * (Real.sqrt (m : ℝ) *
        Real.sqrt (((f : ℝ) + 1) / ((k : ℝ) + 1))) := by ring
    _ ≤ (16 * uses) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left huses (by norm_num : (0 : ℝ) ≤ 16)

/-- Bound the normalized charge of the chosen schedule. A full-row
operation applies the axis transform to disjoint fibers. Dividing by
the number of labels converts its multiplicity to volume per parent
entry before comparing the two normalized width factors. -/
theorem scheduleAxis_le {k f pencils : ℕ} (m b L d charged : ℕ) (hd : 0 < d)
    (free : List FreeRectangle) (shared : ℕ)
    (hcharged : charged ≤ chargedKeyCount (2 ^ b) L)
    (hfree : incidences free ≤ 2 * cartesianIncidence b L)
    (hbound : ∀ rect ∈ free, ∀ x ∈ rect.source ++ rect.destination, x ≤ d)
    (hcover : m ≤ (2 ^ b) ^ (L - L / 2))
    (hf : 0 < f) (hpack : 2 * m * f ≤ k)
    (hcount : (pencils : ℝ) ≤ 16 * Real.sqrt (m : ℝ)) :
    (pencils : ℝ) *
        ((chosenUses (separateUses m d charged free) shared : ℝ) / ((2 : ℝ) ^ b) ^ L) *
        Real.sqrt (((f : ℝ) + 1) / ((k : ℝ) + 1)) ≤
      (32 * d * (2 * (1 + b) ^ L + 2 ^ L) : ℝ) := by
  have h := chosenUses_le m b L d charged hd free shared hcharged hfree hbound hcover
  have hcast : (chosenUses (separateUses m d charged free) shared : ℝ) ≤
      ((2 : ℝ) ^ b) ^ L * (2 * d * (2 * (1 + b) ^ L + 2 ^ L)) := by
    exact_mod_cast h
  have hnormalized : ((chosenUses (separateUses m d charged free) shared : ℝ) /
      ((2 : ℝ) ^ b) ^ L) ≤ 2 * d * (2 * (1 + b) ^ L + 2 ^ L) := by
    rw [div_le_iff₀ (by positivity)]
    simpa only [mul_comm (((2 : ℝ) ^ b) ^ L)] using hcast
  have hr := normalizedAxis_le hf hpack hcount (by positivity) hnormalized
  convert hr using 1
  ring

end AdaptiveDFT.AdaptiveRectangleLedger


