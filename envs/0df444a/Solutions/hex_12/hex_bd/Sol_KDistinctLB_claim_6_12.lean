-- Prove2me | solution 1 for KDistinctLB.claim_6_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:55:53.897922+00:00
-- url     : https://prove2.me/submissions/e25c8e6d-5e3f-49ad-a025-aefb5534c76e

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted

open Classical

open KDistinctLB

theorem solution {n q : ℕ} [NeZero q] (Mc : Finset (HPart n))
    (hMc : ∀ μ ∈ Mc, IsHighlighted μ) (pM : Mc → ℝ) {W : Type*} [Fintype W] [DecidableEq W] :
    Xi (q := q) Mc W * (hlProblem (q := q) Mc pM).psiDel (W := W) (hlKS Mc) =
        (hlProblem (q := q) Mc pM).psiDel (W := W) (hlKS Mc) ∧
      (hlProblem (q := q) Mc pM).combOracleY (W := W) * Xi (q := q) Mc W =
        Xi (q := q) Mc W * (hlProblem (q := q) Mc pM).combOracleY (W := W) := by
  -- the knowledge operator of `L^{∂i}` vanishes on rows whose type does not highlight `i`
  have hzero : ∀ (i : Fin n) (j : RelaxedIdx (fun μ : Mc => μ.1.1) q) (x : Inp n q),
      i ∉ j.1.1.2 → (hlProblem (q := q) Mc pM).knowOp (Ldel (hlKS Mc) i) j x = 0 := by
    intro i j x hi
    have hKT : ∀ μ : Mc,
        (hlProblem (q := q) Mc pM).knowOpT (Ldel (hlKS Mc) i) μ j x = 0 := by
      intro μ
      show ∑ x', (hlProblem (q := q) Mc pM).UpsT μ j x' *
        fourierProj (q := q) (Ldel (hlKS Mc) i μ) x' x = 0
      refine Finset.sum_eq_zero (fun x' _ => ?_)
      by_cases hμ : j.1 = μ
      · have hempty : ∀ S : Finset (Fin n), S ∉ Ldel (hlKS Mc) i μ := by
          intro S hS
          simp only [Ldel, hlKS, hlL, Set.mem_setOf_eq] at hS
          obtain ⟨hS1, hS2⟩ := hS
          apply hS1
          intro b hb
          have := hS2 hb
          rw [Finset.mem_insert] at this
          rcases this with hbi | hbS
          · subst hbi
            rw [← hμ] at hb
            exact absurd hb hi
          · exact hbS
        have hproj : fourierProj (q := q) (Ldel (hlKS Mc) i μ) x' x = 0 := by
          unfold fourierProj
          refine Finset.sum_eq_zero (fun σ _ => ?_)
          rw [if_neg (hempty _)]
        rw [hproj, mul_zero]
      · have hU : (hlProblem (q := q) Mc pM).UpsT μ j x' = 0 := by
          unfold HiddenProblem.UpsT
          rw [if_neg]
          rintro ⟨h1, _⟩
          exact hμ h1
        rw [hU, zero_mul]
    unfold HiddenProblem.knowOp
    simp only [Matrix.sum_apply, Matrix.smul_apply, hKT, smul_zero, Finset.sum_const_zero]
  constructor
  · ext p p'
    simp only [Xi, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single p (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul])
      (fun h => absurd (Finset.mem_univ p) h)]
    rw [if_pos rfl]
    split_ifs with h
    · rw [one_mul]
    · rw [zero_mul]
      symm
      unfold HiddenProblem.psiDel
      split_ifs with h2
      · exact hzero _ _ _ h
      · rfl
  · ext p p'
    simp only [HiddenProblem.combOracleY, Xi, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single p (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul])
      (fun h => absurd (Finset.mem_univ p) h),
      Finset.sum_eq_single p (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul])
      (fun h => absurd (Finset.mem_univ p) h)]
    rw [if_pos rfl, if_pos rfl]
    split_ifs <;> ring
