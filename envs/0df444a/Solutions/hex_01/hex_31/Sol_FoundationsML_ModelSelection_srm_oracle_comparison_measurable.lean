-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_oracle_comparison_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:59:22.53074+00:00
-- url     : https://prove2.me/submissions/da3c1b4f-d17f-4d7a-9e55-298af72fb529

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex
import Theorems.hex_4c.hex_0f.Thm_FoundationsML_ModelSelection_srm_learning_guarantee_measurable

open MeasureTheory

namespace FoundationsML.ModelSelection.OCAux
open FoundationsML.ModelSelection

lemma sum_sign_eq_zero {m : ℕ} (i : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) = 0 := by
  have hinv : Function.Involutive (fun σ : Fin m → Bool => fun j => !σ j) := by
    intro σ; funext j; simp
  have h := Fintype.sum_equiv (hinv.toPerm _) (fun σ : Fin m → Bool => (if σ i then (1 : ℝ) else -1))
    (fun σ => -(if σ i then (1 : ℝ) else -1)) (by
      intro σ; simp only [Function.Involutive.coe_toPerm]
      rcases Bool.eq_false_or_eq_true (σ i) with h | h <;> simp [h])
  rw [Finset.sum_neg_distrib] at h
  linarith

lemma sum_lin_eq_zero {X : Type*} {m : ℕ} (S : Fin m → X) (g : X → ℝ) :
    ∑ σ : Fin m → Bool, (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i) = 0 := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_sign_eq_zero, zero_mul, Finset.sum_const_zero, mul_zero]

lemma erc_nonneg {X : Type*} {m : ℕ} (H : Set (X → ℝ)) (hne : H.Nonempty)
    (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1) (S : Fin m → X) :
    0 ≤ EmpiricalRademacherComplexity H S := by
  unfold EmpiricalRademacherComplexity
  obtain ⟨h0, hh0⟩ := hne
  apply mul_nonneg (by positivity)
  rw [← sum_lin_eq_zero S h0]
  apply Finset.sum_le_sum; intro σ _
  refine le_csSup ?_ (Set.mem_image_of_mem _ hh0)
  refine ⟨∑ i : Fin m, (1 / (m : ℝ)), ?_⟩
  rintro y ⟨p, hp, rfl⟩
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  have : 0 ≤ 1 / (m : ℝ) := by positivity
  rcases hH p hp (S i) with h | h <;> split_ifs <;> rw [h] <;> nlinarith

lemma rc_nonneg {X : Type*} [MeasurableSpace X] (D : Measure X) {m : ℕ} (H : Set (X → ℝ))
    (hne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1) :
    0 ≤ RademacherComplexity D H m :=
  integral_nonneg (fun S => erc_nonneg H hne hH S)

lemma leastIndex_spec {X Y : Type*} (Hk : ℕ → Set (X → Y)) (h : X → Y)
    (hh : ∃ k, 1 ≤ k ∧ h ∈ Hk k) : 1 ≤ LeastIndex Hk h ∧ h ∈ Hk (LeastIndex Hk h) :=
  Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ h ∈ Hk k}) hh

end FoundationsML.ModelSelection.OCAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.OCAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hc_meas : Measurable c) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (hHk_dev : ∀ k, 1 ≤ k → Measurable (fun S : Fin m → X =>
      sSup ((fun h => GeneralizationError D c h - EmpiricalError S c h) '' Hk k)))
    (hHk_ghost : ∀ k, 1 ≤ k → Measurable (fun q : (Fin m → X) × (Fin m → X) =>
      sSup ((fun h => EmpiricalError q.2 c h - EmpiricalError q.1 c h) '' Hk k)))
    (hSRM : (Fin m → X) → (X → ℝ))
    (hSRM_mem : ∀ S, ∃ k, 1 ≤ k ∧ hSRM S ∈ Hk k)
    (hSRM_min : ∀ S, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c (hSRM S) + RademacherComplexity D (Hk (LeastIndex Hk (hSRM S))) m +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM S)) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m))
    (hstar : X → ℝ) (hstar_mem : hstar ∈ ⋃ k ≥ 1, Hk k)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | GeneralizationError D c (hSRM S) ≤
        GeneralizationError D c hstar + 2 * RademacherComplexity D (Hk (LeastIndex Hk hstar)) m +
          Real.sqrt (Real.log (LeastIndex Hk hstar) / m) +
        Real.sqrt (2 * Real.log (3 / δ) / m)}).toReal := by
  set U := ⋃ k ≥ 1, Hk k with hU
  set G : (X → ℝ) → ℝ := fun h => GeneralizationError D c h +
      2 * RademacherComplexity D (Hk (LeastIndex Hk h)) m +
      Real.sqrt (Real.log (LeastIndex Hk h) / m) with hG
  have hHne : U.Nonempty := ⟨hstar, hstar_mem⟩
  have hmain := FoundationsML.ModelSelection.srm_learning_guarantee_measurable D c hc
    hc_meas Hk hHk hHk_meas hNested m hm hHk_sup hHk_dev hHk_ghost hSRM hSRM_mem hSRM_min hHne δ hδ hδ1
  have hGnn : ∀ h ∈ U, 0 ≤ G h := by
    intro h hh
    simp only [hU, Set.mem_iUnion] at hh
    obtain ⟨k, hk, hhk⟩ := hh
    obtain ⟨kh1, hkh⟩ := leastIndex_spec Hk h ⟨k, hk, hhk⟩
    have h3 : 0 ≤ RademacherComplexity D (Hk (LeastIndex Hk h)) m :=
      rc_nonneg D _ ⟨h, hkh⟩ (hHk _ kh1)
    have : 0 ≤ GeneralizationError D c h := ENNReal.toReal_nonneg
    simp only [hG]; positivity
  have hbdd : BddBelow (G '' U) := ⟨0, by rintro y ⟨h, hh, rfl⟩; exact hGnn h hh⟩
  have hle : sInf (G '' U) ≤ G hstar := csInf_le hbdd (Set.mem_image_of_mem G hstar_mem)
  refine hmain.trans ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro S hS
  simp only [Set.mem_setOf_eq] at hS ⊢
  simp only [hG] at hle
  linarith
