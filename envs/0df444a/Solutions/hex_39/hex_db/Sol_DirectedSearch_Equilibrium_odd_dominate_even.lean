-- Prove2me | solution 1 for DirectedSearch.Equilibrium.odd_dominate_even
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:45.673754+00:00
-- url     : https://prove2.me/submissions/f69fdb43-3086-42b3-980c-e36e4c53fcf8

import Mathlib
import Definitions.hex_38.hex_1b.Def_DirectedSearch_Equilibrium_Setting

open MeasureTheory DirectedSearch.Equilibrium
open DirectedSearch.Approx (tailMass tailInt)

private lemma surplus_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable id μ)
    {s t a b : ℝ} (hst : s ≤ t) (hab : a ≤ b) :
    (∫ u in Set.Ici (max t b), u - t ∂μ) ≤ ∫ u in Set.Ici (max s a), u - s ∂μ := by
  have hi (x : ℝ) : Integrable (fun u => u - x) μ := hint.sub (integrable_const x)
  calc
    _ ≤ ∫ u in Set.Ici (max t b), u - s ∂μ :=
      setIntegral_mono_on (hi t).integrableOn (hi s).integrableOn measurableSet_Ici
        (fun u _ => sub_le_sub_left hst u)
    _ ≤ _ := by
      apply setIntegral_mono_set (hi s).integrableOn
      · exact (ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all μ fun u hu =>
          sub_nonneg.mpr ((le_max_left s a).trans hu))
      · exact Filter.Eventually.of_forall fun u hu => (max_le_max hst hab).trans hu

section

variable {ι : Type} [Fintype ι] {δ : ℝ} {lam : ι → ℝ} {F : ι → Measure ℝ}
    (hδ : 0 < δ) (hlam : ∀ i, 0 ≤ lam i) (hprob : ∀ i, IsProbabilityMeasure (F i))
    (hint : ∀ i, Integrable id (F i))

include hδ hlam hprob hint

private lemma response_balance {τ : ι → ℝ} {t : ℝ} (ht : t = ownU δ lam τ F t) :
    t * δ = ∑ i, lam i * ∫ u in Set.Ici (max t (τ i)), u - t ∂(F i) := by
  have hd : 0 < δ + ∑ i, lam i * tailMass (F i) (max t (τ i)) :=
    add_pos_of_pos_of_nonneg hδ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hlam i) ENNReal.toReal_nonneg)
  unfold ownU at ht
  have h := (eq_div_iff hd.ne').mp ht
  rw [mul_add, Finset.mul_sum] at h
  rw [eq_sub_iff_add_eq.mpr h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let := hprob i
  have hi : Integrable (fun u : ℝ => u) (F i) := hint i
  rw [integral_sub hi.integrableOn (integrable_const t), setIntegral_const, smul_eq_mul,
    measureReal_def]
  unfold tailMass tailInt
  ring

private lemma response_nonneg {τ : ι → ℝ} {t : ℝ} (ht : t = ownU δ lam τ F t) :
    0 ≤ t := by
  apply (mul_le_mul_iff_left₀ hδ).mp
  rw [zero_mul, response_balance hδ hlam hprob hint ht]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) ?_
  exact setIntegral_nonneg measurableSet_Ici fun u hu =>
    sub_nonneg.mpr ((le_max_left t (τ i)).trans hu)

private lemma response_reverse {τ σ : ι → ℝ} {s t : ℝ} (h : τ ≤ σ)
    (hs : s = ownU δ lam τ F s) (ht : t = ownU δ lam σ F t) : t ≤ s := by
  by_contra! hst
  apply (not_le.mpr (mul_lt_mul_of_pos_right hst hδ))
  rw [response_balance hδ hlam hprob hint ht, response_balance hδ hlam hprob hint hs]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hlam i)
  let := hprob i
  exact surplus_le (hint i) hst.le (h i)

end

theorem solution {M W : Type} [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (mk : Market M W) (hmk : mk.Standing) (lamM : M → W → ℝ) (lamW : W → M → ℝ)
    (hlamM : ∀ m w, 0 ≤ lamM m w) (hlamW : ∀ w m, 0 ≤ lamW w m)
    (seq : ℕ → (M → ℝ) × (W → ℝ)) (hseq : IsBRSequence mk lamM lamW seq) :
    ∀ i j : ℕ, seq (2 * j) ≤ seq (2 * i + 1) := by
  have h0 (k : ℕ) : seq 0 ≤ seq (k + 1) := by
    rw [hseq.1]
    exact ⟨fun m => response_nonneg hmk.delta_pos (hlamM m) (hmk.prob m)
        (hmk.integrable m) ((hseq.2 k).1 m),
      fun w => response_nonneg hmk.delta_pos (hlamW w) (fun m => hmk.prob m w)
        (fun m => hmk.integrable m w) ((hseq.2 k).2 w)⟩
  have rev {k l : ℕ} (h : seq k ≤ seq l) : seq (l + 1) ≤ seq (k + 1) := by
    exact ⟨fun m => response_reverse hmk.delta_pos (hlamM m) (hmk.prob m)
        (hmk.integrable m) h.2 ((hseq.2 k).1 m) ((hseq.2 l).1 m),
      fun w => response_reverse hmk.delta_pos (hlamW w) (fun m => hmk.prob m w)
        (fun m => hmk.integrable m w) h.1 ((hseq.2 k).2 w) ((hseq.2 l).2 w)⟩
  intro i j
  induction j generalizing i with
  | zero => exact h0 (2 * i)
  | succ j ih =>
    rw [Nat.mul_succ]
    apply rev (l := 2 * j + 1)
    cases i with
    | zero => exact h0 (2 * j)
    | succ i =>
      rw [Nat.mul_succ]
      exact rev (ih i)
