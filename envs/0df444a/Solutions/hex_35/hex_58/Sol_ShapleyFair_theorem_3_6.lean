-- Prove2me | solution 1 for ShapleyFair.theorem_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:00:02.693464+00:00
-- url     : https://prove2.me/submissions/4f938a91-ebab-46bf-b457-6ab8187daa06

import Definitions.hex_cd.hex_ec.Def_ShapleyFair_CappedModel
import Theorems.hex_66.hex_a2.Thm_ShapleyFair_theorem_B_1

open Finset ShapleyFair

namespace SFAux36

lemma harm_K (K : ℕ) (hK : 1 ≤ K) : ∀ N, K ≤ N →
    Real.log (((N:ℝ) + 1) / K) ≤ ∑ r ∈ range N, 1 / max ((r:ℝ) + 1) K := by
  have hKR : (0:ℝ) < K := by exact_mod_cast hK
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have : ∀ r ∈ range K, 1 / max ((r:ℝ) + 1) K = 1 / K := by
      intro r hr
      have : ((r:ℝ) + 1) ≤ K := by
        have := mem_range.1 hr; exact_mod_cast (by omega : r + 1 ≤ K)
      rw [max_eq_right this]
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
    have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((K:ℝ) + 1) / K by positivity)
    have h2 : ((K:ℝ) + 1) / K - 1 = 1 / K := by field_simp; ring
    have h3 : 1 / (K:ℝ) ≤ 1 := by rw [div_le_one hKR]; exact_mod_cast hK
    rw [h2] at h1
    rw [mul_one_div_cancel hKR.ne']
    linarith
  | succ N hN ih =>
    rw [sum_range_succ]
    have hNK : (K:ℝ) ≤ (N:ℝ) + 1 := by exact_mod_cast (by omega : K ≤ N + 1)
    rw [max_eq_left hNK]
    have hN1 : (0:ℝ) < (N:ℝ) + 1 := by positivity
    have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((N:ℝ) + 2) / ((N:ℝ) + 1) by positivity)
    have h2 : Real.log ((((N + 1 : ℕ) : ℝ) + 1) / K) =
        Real.log (((N:ℝ) + 1) / K) + Real.log (((N:ℝ) + 2) / ((N:ℝ) + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; push_cast; field_simp; ring
    have h3 : ((N:ℝ) + 2) / ((N:ℝ) + 1) - 1 = 1 / ((N:ℝ) + 1) := by field_simp; ring
    rw [h2]; rw [h3] at h1; linarith

end SFAux36

theorem solution :
    ∀ n K : ℕ, 0 < n → 1 ≤ K → K ≤ n →
      ∃ β : ℝ, 2 ≤ β ∧
        let I := exponentialCappedInstance n K β
        (∃ C : CappedData I,
          (∀ i e, C.demand i e = 1 / (K : ℝ)) ∧
          aggregateDemand C 0 = (n : ℝ) / K) ∧
        ∀ x : Allocation n 1, ∀ α : ℝ,
          Feasible x → IsSVF I α x → Real.log ((n : ℝ) / K) ≤ α := by
  intro n K hn hK hKn
  have hKR : (0:ℝ) < K := by exact_mod_cast hK
  set A : ℝ := ∑ r ∈ range n, 1 / max ((r:ℝ) + 1) K with hA
  set B : ℝ := Real.log ((n:ℝ) / K) with hB
  have hAB : B < A := by
    have h1 := SFAux36.harm_K K hK n hKn
    have h2 : B < Real.log (((n:ℝ) + 1) / K) := by
      apply Real.log_lt_log (by have : (0:ℝ) < n := by exact_mod_cast hn
                                positivity)
      apply div_lt_div_of_pos_right (by linarith) hKR
    linarith
  have hB0 : 0 ≤ B := Real.log_nonneg (by rw [le_div_iff₀ hKR]; simp; exact_mod_cast hKn)
  have hApos : 0 < A := by linarith
  set β : ℝ := max 2 (A / (A - B)) with hβ
  have hβ2 : 2 ≤ β := le_max_left _ _
  have hβpos : 0 < β := by linarith
  refine ⟨β, hβ2, ?_, ?_⟩
  · refine ⟨⟨fun _ _ => 1 / (K:ℝ), fun _ _ => by positivity,
      fun _ _ => by rw [div_le_one hKR]; exact_mod_cast hK, fun i x _ => ?_⟩, fun _ _ => rfl, ?_⟩
    · simp only [exponentialCappedInstance, min_assoc, min_self]
    · simp only [aggregateDemand, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  · intro x α hx hs
    have hα : 0 < α := lt_of_lt_of_le one_pos hs.1
    set w : Fin n → ℝ := fun i => β ^ (n - i.1) with hw
    have hwpos : ∀ i, 0 < w i := fun i => by positivity
    have hwanti : Antitone w := by
      intro i j hij
      apply pow_le_pow_right₀ (by linarith)
      have := Fin.le_def.1 hij; omega
    have hI : exponentialCappedInstance n K β = singleCappedLinearInstance w (1 / (K:ℝ)) := rfl
    have hd : 0 < 1 / (K:ℝ) ∧ 1 / (K:ℝ) ≤ 1 := ⟨by positivity, by rw [div_le_one hKR]; exact_mod_cast hK⟩
    have hB1 := theorem_B_1 hn w (fun i => (hwpos i).le) hwanti (1 / (K:ℝ)) hd
    -- lower bound on each Shapley value
    have hφ : ∀ i : Fin n, (1 - 1 / β) * w i / max ((i.1:ℝ) + 1) K ≤
        shapleyValue (exponentialCappedInstance n K β) i := by
      intro i
      rw [hI, hB1 i, cappedShapleyClosedForm]
      have hmax : max ((i.1:ℝ) + 1) (1 / (1 / (K:ℝ))) = max ((i.1:ℝ) + 1) K := by
        rw [one_div_one_div]
      have hterm := single_le_sum (f := fun t : Fin n => if i.1 ≤ t.1 then
          (w t - nextValue w t) / max ((t.1 : ℝ) + 1) (1 / (1 / (K:ℝ))) else 0)
        (fun t _ => by
          split_ifs
          · apply div_nonneg _ (le_trans hKR.le (by rw [one_div_one_div]; exact le_max_right _ _))
            unfold nextValue; split_ifs with h
            · exact sub_nonneg.2 (hwanti (Fin.le_def.2 (by simp)))
            · simp [(hwpos t).le]
          · exact le_rfl) (mem_univ i)
      simp only [le_refl, if_true] at hterm
      refine le_trans ?_ hterm
      rw [hmax]
      apply div_le_div_of_nonneg_right _ (le_trans hKR.le (le_max_right _ _))
      have hnext : nextValue w i ≤ w i / β := by
        unfold nextValue; split_ifs with h
        · simp only [hw]
          rw [show n - i.1 = (n - (i.1 + 1)) + 1 by omega, pow_succ]
          field_simp; exact le_rfl
        · exact div_nonneg (hwpos i).le hβpos.le
      have : (1 - 1/β) * w i = w i - w i / β := by ring
      rw [this]; linarith
    -- each agent's share
    have hxi : ∀ i : Fin n, (1 - 1 / β) / (α * max ((i.1:ℝ) + 1) K) ≤ x i 0 := by
      intro i
      have hsv := hs.2 i
      have hv : (exponentialCappedInstance n K β).value i (x i) ≤ w i * x i 0 := by
        simp only [exponentialCappedInstance]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hwpos i).le
      have hM : 0 < max ((i.1:ℝ) + 1) K := lt_of_lt_of_le hKR (le_max_right _ _)
      have h1 : (1 - 1 / β) * w i / max ((i.1:ℝ) + 1) K / α ≤ w i * x i 0 :=
        le_trans (div_le_div_of_nonneg_right (hφ i) hα.le) (le_trans hsv hv)
      rw [div_le_iff₀ (mul_pos hα hM)]
      rw [div_div, div_le_iff₀ (mul_pos hM hα)] at h1
      have := hwpos i
      nlinarith
    have hsum : (1 - 1 / β) * A / α ≤ 1 := by
      calc (1 - 1 / β) * A / α = ∑ i : Fin n, (1 - 1 / β) / (α * max ((i.1:ℝ) + 1) K) := by
            rw [hA, mul_sum, sum_div, ← Fin.sum_univ_eq_sum_range
              (fun r => (1 - 1 / β) * (1 / max ((r:ℝ) + 1) K) / α)]
            refine sum_congr rfl fun i _ => ?_
            field_simp
        _ ≤ ∑ i : Fin n, x i 0 := sum_le_sum fun i _ => hxi i
        _ = 1 := hx.2 0
    rw [div_le_one hα] at hsum
    have hAB' : 0 < A - B := by linarith
    have h1 : A / (A - B) ≤ β := le_max_right _ _
    have h2 : 1 / β ≤ (A - B) / A := by
      rw [div_le_div_iff₀ hβpos hApos]
      rw [div_le_iff₀ hAB'] at h1
      linarith
    have h3 : B ≤ (1 - 1 / β) * A := by
      have : (1 / β) * A ≤ A - B := by rw [le_div_iff₀ hApos] at h2; linarith
      nlinarith
    linarith
