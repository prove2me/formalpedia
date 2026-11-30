-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.sparse_marginal_contraction_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:33:18.774135+00:00
-- url     : https://prove2.me/submissions/edbddee9-b6f7-414f-84cd-9ecb44fd4fc2

import Mathlib
import Theorems.hex_f1.hex_1a.Thm_DirectedGlobalMincut_Sampling_lemma_2_2_sparse

open Classical
open DirectedGlobalMincut.Sampling

namespace SKS

variable {n m : ℕ}

theorem pmf_of_list (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m))
    (hc0 : ∀ i, 0 < c i) (hc1 : ∑ i, c i = 1) :
    ∃ μ : PMF (Finset (Fin m)), (∀ S, μ S ≠ 0 → ∃ i, U i = S) ∧
      ∀ g : Finset (Fin m) → ℝ, ∑ S, (μ S).toReal * g S = ∑ i, c i * g (U i) := by
  let w : Finset (Fin m) → ℝ := fun S => ∑ i ∈ Finset.univ.filter (fun i => U i = S), c i
  have hw0 : ∀ S, 0 ≤ w S := fun S => Finset.sum_nonneg fun i _ => (hc0 i).le
  have hwsum : ∑ S, w S = 1 := by
    rw [← hc1]; exact Finset.sum_fiberwise Finset.univ U c
  let μ : PMF (Finset (Fin m)) := PMF.ofFintype (fun S => ENNReal.ofReal (w S))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => hw0 S), hwsum, ENNReal.ofReal_one])
  have hμ : ∀ S, (μ S).toReal = w S := fun S => by
    simp [μ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 S)]
  refine ⟨μ, fun S hS => ?_, fun g => ?_⟩
  · by_contra hne
    push Not at hne
    apply hS
    have : w S = 0 := Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (hne i)
    simp [μ, PMF.ofFintype_apply, this]
  · simp_rw [hμ]
    simp only [w, Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ U (fun i => c i * g (U i))]
    apply Finset.sum_congr rfl; intro S _; apply Finset.sum_congr rfl; intro i hi
    rw [(Finset.mem_filter.1 hi).2]

end SKS

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) (hq : Dominates G r q) :
    ∃ κ : Finset (Fin m) → PMF (Finset (Fin m)),
      (∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T') ∧
      (∀ T, IsTree G r T → ∀ e,
        ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2) ∧
      ∀ T₀ (t : ℕ), (Finset.univ.filter (fun T =>
        ((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T ≠ 0)).card ≤ (2 * (m + 1)) ^ t := by
  have hex : ∀ T, ∃ μ : PMF (Finset (Fin m)),
      (Finset.univ.filter (fun S => μ S ≠ 0)).card ≤ 2 * (m + 1) ∧
      (IsTree G r T → (∀ T' ∈ μ.support, IsTree G r T') ∧
        ∀ e, ∑ T', (μ T').toReal * incidence T' e ≤ (incidence T e + q e) / 2) := by
    intro T
    by_cases hT : IsTree G r T
    · obtain ⟨k, c, U, hk, hc0, hc1, hU, hmarg⟩ := lemma_2_2_sparse G r T hT q hq
      obtain ⟨μ, hsupp, hsum⟩ := SKS.pmf_of_list k c U hc0 hc1
      refine ⟨μ, ?_, fun _ => ⟨fun T' hT' => ?_, fun e => ?_⟩⟩
      · calc (Finset.univ.filter (fun S => μ S ≠ 0)).card
            ≤ (Finset.univ.image U).card := by
              apply Finset.card_le_card; intro S hS
              obtain ⟨i, hi⟩ := hsupp S (Finset.mem_filter.1 hS).2
              exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
          _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ ≤ 2 * (m + 1) := by simpa using hk
      · obtain ⟨i, hi⟩ := hsupp T' ((PMF.mem_support_iff μ T').1 hT')
        rw [← hi]; exact hU i
      · rw [hsum (fun S => incidence S e)]; exact hmarg e
    · refine ⟨PMF.pure T, ?_, fun h => absurd h hT⟩
      calc (Finset.univ.filter (fun S => (PMF.pure T) S ≠ 0)).card ≤ ({T} : Finset _).card := by
            apply Finset.card_le_card; intro S hS
            have := (Finset.mem_filter.1 hS).2
            rw [PMF.pure_apply] at this
            simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at this
            simp [this]
        _ ≤ 2 * (m + 1) := by simp; omega
  choose κ hκc hκ using hex
  refine ⟨κ, fun T hT => (hκ T hT).1, fun T hT => (hκ T hT).2, fun T₀ t => ?_⟩
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id, pow_zero]
    calc (Finset.univ.filter (fun S => (PMF.pure T₀) S ≠ 0)).card ≤ ({T₀} : Finset _).card := by
          apply Finset.card_le_card; intro S hS
          have := (Finset.mem_filter.1 hS).2
          rw [PMF.pure_apply] at this
          simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at this
          simp [this]
      _ = 1 := Finset.card_singleton _
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set μ := (fun μ => μ.bind κ)^[t] (PMF.pure T₀)
    calc (Finset.univ.filter (fun S => (μ.bind κ) S ≠ 0)).card
        ≤ ((Finset.univ.filter (fun a => μ a ≠ 0)).biUnion
            (fun a => Finset.univ.filter (fun S => κ a S ≠ 0))).card := by
          apply Finset.card_le_card; intro S hS
          have h1 := (Finset.mem_filter.1 hS).2
          have h2 : S ∈ (μ.bind κ).support := (PMF.mem_support_iff _ _).2 h1
          obtain ⟨a, ha, hSa⟩ := (PMF.mem_support_bind_iff _ _ _).1 h2
          exact Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (PMF.mem_support_iff _ _).1 ha⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (PMF.mem_support_iff _ _).1 hSa⟩⟩
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a => μ a ≠ 0),
            (Finset.univ.filter (fun S => κ a S ≠ 0)).card := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a => μ a ≠ 0), 2 * (m + 1) :=
          Finset.sum_le_sum fun a _ => hκc a
      _ = (Finset.univ.filter (fun a => μ a ≠ 0)).card * (2 * (m + 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * (m + 1)) ^ t * (2 * (m + 1)) := Nat.mul_le_mul_right _ ih
      _ = (2 * (m + 1)) ^ (t + 1) := (pow_succ _ _).symm
