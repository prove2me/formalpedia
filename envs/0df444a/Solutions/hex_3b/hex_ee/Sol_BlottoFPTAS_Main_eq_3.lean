-- Prove2me | solution 1 for BlottoFPTAS.Main.eq_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:33:17.529339+00:00
-- url     : https://prove2.me/submissions/20d04131-a83a-4e69-aa25-7f764c56c4d1

import Mathlib
import Definitions.hex_e7.hex_4c.Def_BlottoFPTAS_Main_Game

open MeasureTheory BlottoFPTAS.Main

lemma blotto_eq3_share_meas {n : ℕ} (i : Fin n) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => share (p.1 i) (p.2 i)) := by
  unfold share
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const)
  · exact measurableSet_lt (by fun_prop) (by fun_prop)
  · exact measurableSet_eq_fun (by fun_prop) (by fun_prop)

lemma blotto_eq3_share_nonneg (s t : ℝ) : 0 ≤ share s t := by
  unfold share; split_ifs <;> norm_num

lemma blotto_eq3_share_le (s t : ℝ) : share s t ≤ 1 := by
  unfold share; split_ifs <;> norm_num

lemma blotto_eq3_share_add (s t : ℝ) : share s t + share t s = 1 := by
  unfold share
  rcases lt_trichotomy s t with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]
  · subst h; simp; norm_num
  · simp [h, h.ne, not_lt.2 h.le]

lemma blotto_eq3_payoff_meas {n : ℕ} (w : Fin n → ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => payoff w p.1 p.2) := by
  unfold payoff
  exact Finset.measurable_sum _ fun i _ => (blotto_eq3_share_meas i).const_mul _

lemma blotto_eq3_payoff_nonneg {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (z x : Fin n → ℝ) :
    0 ≤ payoff w z x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (blotto_eq3_share_nonneg _ _)

lemma blotto_eq3_payoff_le {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (z x : Fin n → ℝ) : payoff w z x ≤ 1 := by
  unfold payoff
  calc ∑ i, w i * share (z i) (x i) ≤ ∑ i, w i :=
        Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hw i).le (blotto_eq3_share_le _ _)
    _ = 1 := hs

lemma blotto_eq3_integrable {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (μ : Measure ((Fin n → ℝ) × (Fin n → ℝ))) [IsFiniteMeasure μ] (f : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
    (hf : Measurable f) :
    Integrable (fun p => payoff w (f p).1 (f p).2) μ := by
  refine (integrable_const (1 : ℝ)).mono' ((blotto_eq3_payoff_meas w).comp hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (blotto_eq3_payoff_nonneg w hw _ _)]
  exact blotto_eq3_payoff_le w hw hs _ _

lemma blotto_eq3_bdd {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (c : ℝ) :
    BddAbove (Set.range fun z : X n c => ∫ x, payoff w z.1 x ∂μ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨z, rfl⟩
  calc ∫ x, payoff w z.1 x ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => blotto_eq3_payoff_nonneg w hw _ _)
          (integrable_const _) (Filter.Eventually.of_forall fun x => blotto_eq3_payoff_le w hw hs _ _)
    _ = 1 := by simp

/-- If `μ` lives on `X n c` then `∫ g dμ ≤ U w ν c` where `g z = ∫ payoff w z x dν`. -/
lemma blotto_eq3_avg_le {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (μ ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : ℝ)
    (hμ : μ (X n c)ᶜ = 0) :
    ∫ z, (∫ x, payoff w z x ∂ν) ∂μ ≤ U w ν c := by
  have hae : ∀ᵐ z ∂μ, z ∈ X n c := measure_eq_zero_iff_ae_notMem.1 hμ |>.mono fun z hz => by
    simpa using hz
  calc ∫ z, (∫ x, payoff w z x ∂ν) ∂μ ≤ ∫ _z, U w ν c ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
          integral_nonneg fun x => blotto_eq3_payoff_nonneg w hw _ _) (integrable_const _) ?_
        filter_upwards [hae] with z hz
        exact le_ciSup (f := fun z : X n c => ∫ x, payoff w z.1 x ∂ν)
          (blotto_eq3_bdd w hw hs ν c) ⟨z, hz⟩
    _ = U w ν c := by simp

theorem solution {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) (hsum : ∑ i, v i = 1)
    (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1) (μA μB : Measure (Fin n → ℝ))
    (hA : IsStrategy n 1 μA) (hB : IsStrategy n b μB) :
    regA v μA μB + regB v b μA μB = U v μB 1 + U v μA b - 1 ∧
      ∀ ε : ℝ, U v μB 1 + U v μA b ≤ 1 + ε → IsEpsNash v b ε μA μB := by
  obtain ⟨hAp, hAX⟩ := hA
  obtain ⟨hBp, hBX⟩ := hB
  have iA : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => uA v p.1 p.2) (μA.prod μB) :=
    blotto_eq3_integrable v hv hsum _ id measurable_id
  have iB : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => uB v p.1 p.2) (μA.prod μB) :=
    blotto_eq3_integrable v hv hsum _ Prod.swap measurable_swap
  have hsum1 : expUA v μA μB + expUB v μA μB = 1 := by
    unfold expUA expUB
    rw [← integral_add iA iB]
    have : ∀ p : (Fin n → ℝ) × (Fin n → ℝ), uA v p.1 p.2 + uB v p.1 p.2 = 1 := by
      intro p
      simp only [uA, uB, payoff, ← Finset.sum_add_distrib, ← mul_add, blotto_eq3_share_add,
        mul_one, hsum]
    simp [this]
  have hregA : regA v μA μB = U v μB 1 - expUA v μA μB := rfl
  have hregB : regB v b μA μB = U v μA b - expUB v μA μB := rfl
  have key : regA v μA μB + regB v b μA μB = U v μB 1 + U v μA b - 1 := by
    rw [hregA, hregB, ← hsum1]; ring
  have nA : 0 ≤ regA v μA μB := by
    rw [hregA, sub_nonneg]
    have : expUA v μA μB = ∫ x, (∫ y, payoff v x y ∂μB) ∂μA := integral_prod _ iA
    rw [this]
    exact blotto_eq3_avg_le v hv hsum μA μB 1 hAX
  have nB : 0 ≤ regB v b μA μB := by
    rw [hregB, sub_nonneg]
    have : expUB v μA μB = ∫ y, (∫ x, payoff v y x ∂μA) ∂μB := integral_prod_symm _ iB
    rw [this]
    exact blotto_eq3_avg_le v hv hsum μB μA b hBX
  refine ⟨key, fun ε hε => ⟨⟨hAp, hAX⟩, ⟨hBp, hBX⟩, ?_, ?_⟩⟩ <;> linarith
