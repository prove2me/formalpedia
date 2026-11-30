-- Prove2me | solution 1 for JLPotAB.ab_gamma_fresh
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:13:33.356138+00:00
-- url     : https://prove2.me/submissions/05ac10b0-8b9d-4603-b031-b32bb314260c

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework
import Definitions.hex_e0.hex_60.Def_JLPot_AB
import Theorems.hex_96.hex_b5.Thm_JLPotAB_ab_density

open MeasureTheory Set

namespace AGAux
open JLPot JLPotAB

variable {n : ℕ}

theorem bidCDF_mono (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (w : Fin (n + 1)) : Monotone (bidCDF μ w) := by
  intro a b hab
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (fun p (hp : p.2 ≤ a) => show p.2 ≤ b from le_trans hp hab))

theorem maxBid_meas : Measurable (maxBid : (Fin (n + 1) → ℝ × ℝ) → ℝ) := by
  have : (maxBid : (Fin (n + 1) → ℝ × ℝ) → ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun j => fun x : Fin (n + 1) → ℝ × ℝ => (x j).2) := by
    funext x; simp [maxBid, Finset.sup'_apply]
  rw [this]
  exact Finset.measurable_sup' _ (fun j _ => (measurable_pi_apply j).snd)

theorem maxVal_meas : Measurable (maxVal : (Fin (n + 1) → ℝ × ℝ) → ℝ) := by
  have : (maxVal : (Fin (n + 1) → ℝ × ℝ) → ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun j => fun x : Fin (n + 1) → ℝ × ℝ => (x j).1) := by
    funext x; simp [maxVal, Finset.sup'_apply]
  rw [this]
  exact Finset.measurable_sup' _ (fun j _ => (measurable_pi_apply j).fst)

theorem pi_update {N : ℕ} {X : Type*} [MeasurableSpace X] (μ : Fin N → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (w : Fin N) (f : (Fin N → X) → ENNReal)
    (hf : Measurable f) :
    ∫⁻ y, f y ∂(Measure.pi μ) = ∫⁻ q, ∫⁻ y, f (Function.update y w q) ∂(Measure.pi μ) ∂(μ w) := by
  have hupd : Measurable (fun p : (Fin N → X) × X => Function.update p.1 w p.2) :=
    measurable_update'
  have hg : Measurable (fun y => ∫⁻ q, f (Function.update y w q) ∂(μ w)) :=
    (hf.comp hupd).lintegral_prod_right'
  have key : ∫⁻ y, f y ∂(Measure.pi μ) =
      ∫⁻ y, (∫⁻ q, f (Function.update y w q) ∂(μ w)) ∂(Measure.pi μ) := by
    refine lintegral_eq_of_lmarginal_eq {w} hf hg ?_
    funext x
    rw [lmarginal_singleton, lmarginal_singleton]
    simp only [Function.update_idem]
    rw [lintegral_const, measure_univ, mul_one]
  rw [key, lintegral_lintegral_swap]
  exact (hf.comp hupd).aemeasurable

theorem maxBid_update_le (y : Fin (n + 1) → ℝ × ℝ) (w : Fin (n + 1)) (q : ℝ × ℝ) (b : ℝ) :
    maxBid (Function.update y w q) ≤ b ↔ q.2 ≤ b ∧ ∀ k, k ≠ w → (y k).2 ≤ b := by
  unfold maxBid
  rw [Finset.sup'_le_iff]
  constructor
  · intro hh
    refine ⟨?_, fun k hk => ?_⟩
    · have := hh w (Finset.mem_univ _); simpa using this
    · have := hh k (Finset.mem_univ _); simpa [Function.update_of_ne hk] using this
  · rintro ⟨h1, h2⟩ k _
    by_cases hk : k = w
    · subst hk; simpa using h1
    · simpa [Function.update_of_ne hk] using h2 k hk

theorem le_maxBid_update (y : Fin (n + 1) → ℝ × ℝ) (w : Fin (n + 1)) (q : ℝ × ℝ) :
    q.2 ≤ maxBid (Function.update y w q) := by
  unfold maxBid
  have := Finset.le_sup' (fun j => (Function.update y w q j).2) (Finset.mem_univ w)
  simp only [Function.update_self] at this
  exact this

theorem maxVal_update_mono (y : Fin (n + 1) → ℝ × ℝ) (w : Fin (n + 1)) (p q : ℝ × ℝ)
    (hqp : q.1 ≤ p.1) : maxVal (Function.update y w q) ≤ maxVal (Function.update y w p) := by
  unfold maxVal
  refine Finset.sup'_le _ _ (fun k _ => ?_)
  by_cases hk : k = w
  · subst hk
    have := Finset.le_sup' (fun j => (Function.update y k p j).1) (Finset.mem_univ k)
    simp only [Function.update_self] at this ⊢
    exact le_trans hqp this
  · have := Finset.le_sup' (fun j => (Function.update y w p j).1) (Finset.mem_univ k)
    simp only [Function.update_of_ne hk] at this ⊢
    exact this

theorem key (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (w : Fin (n + 1)) (φ : ℝ → ℝ → ENNReal) (hφ : Measurable (Function.uncurry φ))
    (hmono : ∀ b, Monotone (φ b)) (p : ℝ × ℝ)
    (hq : ∀ᵐ q ∂(μ w), q.2 ≤ p.2 → q.1 ≤ p.1) :
    ∫⁻ y, (if maxBid y ≤ p.2 then φ p.2 (maxVal y) else 0) ∂(Measure.pi μ) ≤
      ENNReal.ofReal (bidCDF μ w p.2) *
        ∫⁻ y, (if maxBid (Function.update y w p) ≤ p.2 then
          φ (maxBid (Function.update y w p)) (maxVal (Function.update y w p)) else 0)
          ∂(Measure.pi μ) := by
  classical
  set K := ∫⁻ y, (if maxBid (Function.update y w p) ≤ p.2 then
          φ (maxBid (Function.update y w p)) (maxVal (Function.update y w p)) else 0)
          ∂(Measure.pi μ) with hK
  have hmeas : Measurable (fun y : Fin (n + 1) → ℝ × ℝ =>
      if maxBid y ≤ p.2 then φ p.2 (maxVal y) else 0) :=
    Measurable.ite (measurableSet_le maxBid_meas measurable_const)
      (hφ.comp (measurable_const.prodMk maxVal_meas)) measurable_const
  rw [pi_update μ w _ hmeas]
  calc ∫⁻ q, ∫⁻ y, (if maxBid (Function.update y w q) ≤ p.2 then
          φ p.2 (maxVal (Function.update y w q)) else 0) ∂(Measure.pi μ) ∂(μ w)
      ≤ ∫⁻ q, ({q : ℝ × ℝ | q.2 ≤ p.2}.indicator (fun _ => K) q) ∂(μ w) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hq] with q hq'
        by_cases hqb : q.2 ≤ p.2
        · rw [indicator_of_mem (show q ∈ {q : ℝ × ℝ | q.2 ≤ p.2} from hqb)]
          refine lintegral_mono (fun y => ?_)
          by_cases hc : maxBid (Function.update y w q) ≤ p.2
          · rw [if_pos hc]
            obtain ⟨_, hoth⟩ := (maxBid_update_le y w q p.2).1 hc
            have hc' : maxBid (Function.update y w p) ≤ p.2 :=
              (maxBid_update_le y w p p.2).2 ⟨le_refl _, hoth⟩
            rw [if_pos hc']
            have heq : maxBid (Function.update y w p) = p.2 :=
              le_antisymm hc' (le_maxBid_update y w p)
            rw [heq]
            exact hmono p.2 (maxVal_update_mono y w p q (hq' hqb))
          · rw [if_neg hc]; exact zero_le
        · rw [indicator_of_notMem (show q ∉ {q : ℝ × ℝ | q.2 ≤ p.2} from hqb)]
          have : ∀ y, ¬ maxBid (Function.update y w q) ≤ p.2 := fun y hc =>
            hqb ((maxBid_update_le y w q p.2).1 hc).1
          simp [this]
    _ = K * μ w {q : ℝ × ℝ | q.2 ≤ p.2} :=
        lintegral_indicator_const (measurableSet_le measurable_snd measurable_const) K
    _ = ENNReal.ofReal (bidCDF μ w p.2) * K := by
        rw [mul_comm, bidCDF, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end AGAux

open JLPot JLPotAB in
theorem solution {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : Reg μ g V)
    (w : Fin (n + 1)) (φ : ℝ → ℝ → ENNReal) (hφ : Measurable (Function.uncurry φ))
    (hmono : ∀ b, Monotone (φ b)) :
    ∫⁻ b in Ioi g, ENNReal.ofReal (rate μ w b) *
      ∫⁻ y, (if maxBid y ≤ b then φ b (maxVal y) else 0) ∂(Measure.pi μ) ≤
    ∫⁻ p, (if g < p.2 then ∫⁻ y, (if maxBid (Function.update y w p) ≤ p.2 then
        φ (maxBid (Function.update y w p)) (maxVal (Function.update y w p)) else 0)
        ∂(Measure.pi μ) else 0) ∂(μ w) := by
  classical
  have := h.prob
  set H : ℝ → ENNReal := fun b =>
    ∫⁻ y, (if maxBid y ≤ b then φ b (maxVal y) else 0) ∂(Measure.pi μ) with hH
  have hHm : Measurable H := by
    have hF : Measurable (fun z : (Fin (n + 1) → ℝ × ℝ) × ℝ =>
        if maxBid z.1 ≤ z.2 then φ z.2 (maxVal z.1) else 0) :=
      Measurable.ite (measurableSet_le (AGAux.maxBid_meas.comp measurable_fst) measurable_snd)
        (hφ.comp (measurable_snd.prodMk (AGAux.maxVal_meas.comp measurable_fst)))
        measurable_const
    exact hF.lintegral_prod_left'
  set f : ℝ → ENNReal := fun b => H b / ENNReal.ofReal (bidCDF μ w b) with hfdef
  have hfm : Measurable f :=
    hHm.div (ENNReal.measurable_ofReal.comp (AGAux.bidCDF_mono μ w).measurable)
  have hpos : ∀ b, g < b → 0 < bidCDF μ w b := by
    intro b hb
    have ht := h.top_pos b hb
    rcases (ENNReal.toReal_nonneg : (0:ℝ) ≤ bidCDF μ w b).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have : topCDF μ b = 0 := Finset.prod_eq_zero (Finset.mem_univ w) h1.symm
      linarith
  have step1 : ∫⁻ b in Ioi g, ENNReal.ofReal (rate μ w b) * H b =
      ∫⁻ b in Ioi g, ENNReal.ofReal (deriv (bidCDF μ w) b) * f b := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun b hb => ?_)
    have hb' := hpos b hb
    simp only [hfdef, rate]
    rw [ENNReal.ofReal_div_of_pos hb', div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      mul_comm (ENNReal.ofReal (bidCDF μ w b))⁻¹ (H b)]
  rw [step1, ← ab_density μ g V h w f hfm]
  refine lintegral_mono_ae ?_
  filter_upwards [h.mono w] with p hp
  by_cases hg : g < p.2
  · rw [if_pos hg, if_pos hg]
    apply ENNReal.div_le_of_le_mul
    rw [mul_comm]
    refine AGAux.key μ w φ hφ hmono p ?_
    have hna : ∀ᵐ q ∂(μ w), q ∉ {q : ℝ × ℝ | q.2 = p.2} :=
      (measure_eq_zero_iff_ae_notMem).1 (h.noatom w p.2 hg)
    filter_upwards [hp, hna] with q hq1 hq2 hle
    exact hq1 hg (lt_of_le_of_ne hle hq2)
  · rw [if_neg hg, if_neg hg]
