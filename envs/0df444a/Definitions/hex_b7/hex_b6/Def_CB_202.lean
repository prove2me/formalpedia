-- Prove2me | Definitions.hex_b7.hex_b6.Def_CB_202
-- name    : CB_202
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T05:41:08.603463+00:00
-- url     : https://prove2.me/theorems/b7b69969-dda0-551c-a845-b33a10bc6d41
-- title:
--   Coordinating Boundaries library, part 202
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.TOP.Out` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_200`, `Definitions.Def_CB_22`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_fe.hex_0f.Def_CB_200
import Definitions.hex_96.hex_96.Def_CB_22

section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Top
open Alg Smp Wrap
theorem le_maxAbs_of_mem (y : List ℤ) (z : ℤ) (hz : z ∈ y) : z.natAbs ≤ maxAbs y := by
  unfold maxAbs
  induction y with
  | nil => simp at hz
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hz with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)
theorem toNat_getD_le (y : List ℤ) (i : ℕ) : (y.getD i 0).toNat ≤ maxAbs y := by
  by_cases hi : i < y.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact le_trans (by omega) (le_maxAbs_of_mem y _ (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ (by omega)]; simp
theorem feasB_entries (L : LInst) (s : LSched) (h : feasB L s = true) (t : ℕ × ℕ × ℕ) (ht : t ∈ s) :
    t.1 < L.2.length ∧ t.2.1 < L.1 ∧ t.2.2 + (job L t.1).1 ≤ (job L t.1).2.2 := by
  unfold feasB at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, h2⟩, _⟩ := h
  obtain ⟨⟨⟨a, b⟩, _⟩, d⟩ := h2 t ht
  exact ⟨a, b, d⟩
theorem parse_entries (y : List ℤ) (t : ℕ × ℕ × ℕ)
    (h : t.1 < (parseIn y).1.2.length ∧ t.2.1 < (parseIn y).1.1 ∧
      t.2.2 + (job (parseIn y).1 t.1).1 ≤ (job (parseIn y).1 t.1).2.2) :
    t.1 ≤ maxAbs y ∧ t.2.1 ≤ maxAbs y ∧ t.2.2 ≤ maxAbs y := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [parseIn, List.length_map, List.length_range] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (le_of_lt (lt_of_lt_of_le h1 (min_le_left _ _))) (toNat_getD_le _ _)
  · exact le_trans (le_of_lt h2) (toNat_getD_le _ _)
  · have hj : job (parseIn y).1 t.1 = ((y.getD (2 + 3 * t.1) 0).toNat, (y.getD (3 + 3 * t.1) 0).toNat,
        (y.getD (4 + 3 * t.1) 0).toNat) := by
      unfold job
      simp only [parseIn]
      rw [List.getD_eq_getElem _ _ (by simpa using h1)]
      simp
    rw [hj] at h3
    exact le_trans (by simp only at h3; omega) (toNat_getD_le y (4 + 3 * t.1))
theorem feasB_Gcore_out (L : LInst) (o : Option (ℕ × ℕ)) (cs : List Bool) : feasB L (Gcore L o cs) = true := by
  cases o with
  | none => exact EX_spec.2.1 (2, 3 ^ eEX 2, L)
  | some kf => exact feasB_better' _ _ _
theorem G_out (y : List ℤ) (cs : List Bool) : ∀ z ∈ G (y, cs), z.natAbs ≤ maxAbs y := by
  intro z hz
  unfold G toOut at hz
  obtain ⟨t, ht, hzt⟩ := List.mem_flatMap.mp hz
  have hf := feasB_Gcore_out (parseIn (y, cs).1).1 (parseIn (y, cs).1).2 (y, cs).2
  obtain ⟨a, b, c⟩ := parse_entries y t (feasB_entries _ _ hf t ht)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hzt
  rcases hzt with h | h | h <;> subst h <;> simpa
end CoordBoundaries.Throughput.Top
end


