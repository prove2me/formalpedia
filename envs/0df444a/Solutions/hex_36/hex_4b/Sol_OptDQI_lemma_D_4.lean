-- Prove2me | solution 1 for OptDQI.lemma_D_4
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T12:27:34.655139+00:00
-- url     : https://prove2.me/submissions/c4e8105b-06fb-4ccc-b509-b6b5f1dc0cb4

import Mathlib
import Definitions.hex_81.hex_b7.Def_OptDQI_PEEA

namespace OptDQI
open Polynomial

variable {F : Type*} [Field F]

lemma d4_deg_le (A B : F[X]) (hAB : degZ B < degZ A) (k : ℕ)
    (hrun : ∀ j < k, peeaSeq A B (j + 1) ≠ 0) (j : ℕ) (hj : j < k) :
    (peeaSeq A B (j + 1)).degree ≤ (peeaSeq A B j).degree := by
  cases j with
  | zero =>
    show B.degree ≤ A.degree
    by_cases hB : B = 0
    · simp [hB]
    have hA : A ≠ 0 := by
      intro hA; unfold degZ at hAB; rw [if_pos hA, if_neg hB] at hAB; omega
    unfold degZ at hAB; rw [if_neg hA, if_neg hB] at hAB
    rw [degree_eq_natDegree hA, degree_eq_natDegree hB]
    exact_mod_cast (by omega : B.natDegree ≤ A.natDegree)
  | succ j =>
    have hne := hrun j (by omega)
    show (peeaSeq A B j % peeaSeq A B (j + 1)).degree ≤ (peeaSeq A B (j + 1)).degree
    exact (EuclideanDomain.mod_lt _ hne).le

lemma d4_quot_ne (A B : F[X]) (hAB : degZ B < degZ A) (k : ℕ)
    (hrun : ∀ j < k, peeaSeq A B (j + 1) ≠ 0) (j : ℕ) (hj : j < k) :
    peeaQuot A B (j + 1) ≠ 0 := by
  show peeaSeq A B j / peeaSeq A B (j + 1) ≠ 0
  rw [Ne, Polynomial.div_eq_zero_iff (hrun j hj), not_lt]
  exact d4_deg_le A B hAB k hrun j hj

lemma d4_natDeg (A B : F[X]) (hAB : degZ B < degZ A) (k : ℕ)
    (hrun : ∀ j < k, peeaSeq A B (j + 1) ≠ 0) (j : ℕ) (hj : j < k) :
    ((peeaQuot A B (j + 1)).natDegree : ℤ) = quotDeg A B (j + 1) := by
  show _ = degZ _
  unfold degZ; rw [if_neg (d4_quot_ne A B hAB k hrun j hj)]

theorem d4_main (A B : F[X]) (hAB : degZ B < degZ A) (k : ℕ)
    (hrun : ∀ j < k, peeaSeq A B (j + 1) ≠ 0) :
    fullCycles A B k = 3 * Dsum A B k + Ssum A B k - quotDeg A B k + 2 * k + 1 := by
  induction k with
  | zero => simp [fullCycles, Dsum, Ssum, quotDeg]
  | succ k ih =>
    have ih' := ih fun j hj => hrun j (by omega)
    have hnd := d4_natDeg A B hAB (k + 1) hrun k (by omega)
    unfold fullCycles Dsum Ssum at *
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih']
    simp only [iterCycles, stage1, stage2, stage3, stage4, hnd]
    push_cast; ring

end OptDQI

open Polynomial in
theorem solution {F : Type*} [Field F] [Fintype F] (A B : F[X]) (hAB : OptDQI.degZ B < OptDQI.degZ A)
    (k : ℕ) (hrun : ∀ j < k, OptDQI.peeaSeq A B (j + 1) ≠ 0) :
    OptDQI.fullCycles A B k = 3 * OptDQI.Dsum A B k + OptDQI.Ssum A B k - OptDQI.quotDeg A B k + 2 * k + 1 :=
  OptDQI.d4_main A B hAB k hrun
