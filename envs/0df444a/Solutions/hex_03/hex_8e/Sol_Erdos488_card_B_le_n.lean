-- Prove2me | solution 1 for Erdos488.card_B_le_n
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:40:23.646744+00:00
-- url     : https://prove2.me/submissions/368c998c-bf62-42c9-99a7-d406915c1dc3

import Mathlib
import Definitions.hex_37.hex_7a.Def_E488_Counting
import Theorems.hex_b2.hex_a1.Thm_Erdos488_mem_window_of_dvd

open Finset
open scoped Classical
open Erdos488
variable (T : ℕ)
theorem solution (hT : 1 ≤ T) :
    #{k ∈ Icc 1 (67 * T - 1) | k ∈ Bset (Aset T)} = #(Aset T) := by
  congr 1
  ext k
  simp only [Bset, Aset, mem_filter, mem_Icc, mem_Ioc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hk1, hkn⟩, -, a, ha, hak⟩
    obtain ⟨hkS, hTk⟩ := mem_window_of_dvd ha.2 ha.1.1 hk1 hkn hak
    exact ⟨⟨hTk, hkn⟩, hkS⟩
  · rintro ⟨⟨hTk, hkn⟩, hkS⟩
    refine ⟨⟨by omega, hkn⟩, by omega, k, ?_, dvd_rfl⟩
    exact ⟨⟨hTk, hkn⟩, hkS⟩
