-- Prove2me | solution 1 for AgnosticTNS.Aux.T36.copy_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:12:09.075466+00:00
-- url     : https://prove2.me/submissions/1b0be573-057b-4468-baf4-1162f0bfff88

import Mathlib
import Definitions.hex_91.hex_0c.Def_AgnosticTNS_gammaP
import Definitions.hex_d7.hex_8b.Def_AgnosticTNS_aAgn
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid

namespace AgnosticTNS.Aux.T36pf
open AgnosticTNS

lemma M_card_le {d n : ℕ} {Ls : LearningSequence n} (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ)
    (hv : run.IsValid p Λ) (i : Fin Ls.L) :
    (Mset Ls run.R i).card ≤ (Ls.F i).card + ∑ j ∈ Ls.I i, p j := by
  have hR : ∀ j, (run.R j).card ≤ p j := by
    intro j
    by_cases h : (Mset Ls run.R j).card ≤ p j
    · rw [hv.1 j h]; exact h
    · exact (hv.2.1 j (by omega)).2.1.le
  unfold Mset
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hR j)

end AgnosticTNS.Aux.T36pf

open AgnosticTNS AgnosticTNS.Aux.T36pf in
theorem solution {n d χ : ℕ} (G : SimpleGraph (Fin n)) (Ls : LearningSequence n) (ε ϑ : ℝ)
    (hε : 0 < ε) (hϑ : 0 < ϑ) (hχ : 1 ≤ χ) :
    (∀ i, 1 / gammaP G χ Ls ε ϑ i ^ 2 = (128 * (rr G χ Ls i : ℝ)) ^ 2 / alphaP Ls ε ϑ ^ 4 ∧
      1 / gammaP G χ Ls ε ϑ i ^ 2 ≤
        2 ^ 22 * ((Finset.univ.sup (rr G χ Ls) : ℕ) : ℝ) ^ 2 * (Ls.L : ℝ) ^ 4 / (min ε ϑ) ^ 4) ∧
    ∀ run : Run d n Ls, run.IsValid (pP d G χ Ls ε ϑ) (LambdaP G χ Ls ε ϑ) →
      ∀ i, (Mset Ls run.R i).card ≤ Finset.univ.sup (aAgn d G χ Ls ε ϑ) := by
  refine ⟨fun i => ?_, fun run hv i => ?_⟩
  · have hu : 0 < min ε ϑ := lt_min hε hϑ
    have hL : (0 : ℝ) < Ls.L := by exact_mod_cast Ls.L_pos
    have hr1 : (1 : ℝ) ≤ rr G χ Ls i := by
      have : 1 ≤ rr G χ Ls i := Nat.one_le_pow _ _ hχ
      exact_mod_cast this
    have hα : alphaP Ls ε ϑ ≠ 0 := by unfold alphaP; positivity
    have e1 : 1 / gammaP G χ Ls ε ϑ i ^ 2 = (128 * (rr G χ Ls i : ℝ)) ^ 2 / alphaP Ls ε ϑ ^ 4 := by
      unfold gammaP
      have : (rr G χ Ls i : ℝ) ≠ 0 := by linarith
      field_simp
    refine ⟨e1, ?_⟩
    rw [e1]
    have hrmax : (rr G χ Ls i : ℝ) ≤ ((Finset.univ.sup (rr G χ Ls) : ℕ) : ℝ) := by
      exact_mod_cast Finset.le_sup (f := rr G χ Ls) (Finset.mem_univ i)
    have e2 : (128 * (rr G χ Ls i : ℝ)) ^ 2 / alphaP Ls ε ϑ ^ 4 =
        2 ^ 22 * (rr G χ Ls i : ℝ) ^ 2 * (Ls.L : ℝ) ^ 4 / (min ε ϑ) ^ 4 := by
      unfold alphaP
      field_simp
      ring
    rw [e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h0 : (0 : ℝ) ≤ rr G χ Ls i := by linarith
    have : (rr G χ Ls i : ℝ) ^ 2 ≤ ((Finset.univ.sup (rr G χ Ls) : ℕ) : ℝ) ^ 2 := by gcongr
    have h4 : (0 : ℝ) ≤ (Ls.L : ℝ) ^ 4 := by positivity
    nlinarith
  · refine (M_card_le run _ _ hv i).trans ?_
    exact Finset.le_sup (f := aAgn d G χ Ls ε ϑ) (Finset.mem_univ i)
