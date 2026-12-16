-- Prove2me | solution 1 for Sublemma.NumberTheory.exists_bigPrime_dvd
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T18:06:09.022585+00:00
-- url     : https://prove2.me/submissions/dd6c65dd-1a4f-4607-85c3-b287dbefde1c

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Interval
import Definitions.hex_8d.hex_96.Def_Sublemma_NumberTheory_IsSmooth

open Sublemma.NumberTheory

theorem solution {y : ℝ} {m N : ℕ} (hm : m ≤ N) (h : ¬ IsSmooth y m) :
    ∃ p ∈ (Finset.Ioc ⌊y⌋₊ N).filter Nat.Prime, p ∣ m := by
  simp only [IsSmooth, not_forall, not_le] at h
  obtain ⟨p, hp, hyp⟩ := h
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hmem := Finset.mem_Ioc.mpr
    ⟨(Nat.floor_lt' hprime.ne_zero).mpr hyp, (Nat.le_of_mem_primeFactors hp).trans hm⟩
  exact ⟨p, Finset.mem_filter.mpr ⟨hmem, hprime⟩, Nat.dvd_of_mem_primeFactors hp⟩
