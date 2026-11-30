-- Prove2me | solution 1 for ParallelMatroidBasis.Main.fact_3_17
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T21:13:48.888709+00:00
-- url     : https://prove2.me/submissions/afac8614-a119-444d-8e75-d071f232b66c

import Mathlib
import Definitions.hex_a8.hex_f7.Def_ParallelMatroidBasis_Main_KL

noncomputable section
open Classical MeasureTheory
open ParallelMatroidBasis.Main

open InformationTheory

lemma cm_rn_pt (μ ν : Measure Bool) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≪ ν)
    (x : Bool) (hx : ν {x} ≠ 0) : μ.rnDeriv ν x = μ {x} / ν {x} := by
  have h1 := Measure.setLIntegral_rnDeriv h {x}
  rw [lintegral_singleton] at h1
  rw [← h1, ENNReal.mul_div_cancel_right hx (measure_ne_top _ _)]

theorem solution {X : Type*} [MeasurableSpace X] (ν π : Measure X) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure π] (K : ℝ) (hK : 0 ≤ K) (hKL : klBits ν π ≤ ENNReal.ofReal K)
    (G : Set X) (hG : MeasurableSet G) (hνG : (1 / 2 : ENNReal) ≤ ν G) :
    ENNReal.ofReal (1 / 4 * (2 : ℝ) ^ (-2 * K)) ≤ π G := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set g : X → Bool := fun x => decide (x ∈ G) with hg_def
  have pre : g ⁻¹' {true} = G := by ext x; simp [g]
  have pref : g ⁻¹' {false} = Gᶜ := by ext x; simp [g]
  have hg : Measurable g := measurable_to_bool (by rw [pre]; exact hG)
  have : IsProbabilityMeasure (ν.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have : IsProbabilityMeasure (π.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have mt : ∀ μ : Measure X, μ.map g {true} = μ G := by
    intro μ; rw [Measure.map_apply hg (measurableSet_singleton _), pre]
  have mf : ∀ μ : Measure X, μ.map g {false} = μ Gᶜ := by
    intro μ; rw [Measure.map_apply hg (measurableSet_singleton _), pref]
  have hKL' : klDiv ν π ≤ ENNReal.ofReal (K * Real.log 2) := by
    unfold klBits at hKL
    rw [ENNReal.div_le_iff (by simpa using hlog2) ENNReal.ofReal_ne_top] at hKL
    rwa [ENNReal.ofReal_mul hK]
  have hKL2 := (klDiv_map_le ν π hg).trans hKL'
  set P := (ν G).toReal with hP
  set Q := (π G).toReal with hQ
  have hνG' : ν G = ENNReal.ofReal P := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hπG' : π G = ENNReal.ofReal Q := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hQ0 : 0 ≤ Q := ENNReal.toReal_nonneg
  have hP1 : P ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν) (s := G)); simpa using this
  have hQ1 : Q ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := π) (s := G)); simpa using this
  have hPh : 2⁻¹ ≤ P := by
    have := ENNReal.toReal_mono (measure_ne_top ν G) hνG; simpa using this
  have hνc : ν Gᶜ = ENNReal.ofReal (1 - P) := by
    rw [prob_compl_eq_one_sub hG, ENNReal.ofReal_sub _ hP0, ENNReal.ofReal_one, ← hνG']
  have hπc : π Gᶜ = ENNReal.ofReal (1 - Q) := by
    rw [prob_compl_eq_one_sub hG, ENNReal.ofReal_sub _ hQ0, ENNReal.ofReal_one, ← hπG']
  have e : (1/4:ℝ) * 2 ^ (-2*K) = Real.exp (Real.log 2 * (-2*K - 2)) := by
    rw [← Real.rpow_def_of_pos (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_two]; ring
  rcases hQ1.lt_or_eq with hQlt | hQeq
  swap
  · rw [hπG', hQeq, e]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_one_iff]; nlinarith
  have hac : ν.map g ≪ π.map g := by
    by_contra h
    rw [klDiv_of_not_ac h] at hKL2
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hKL2)
  have hQpos : 0 < Q := by
    rcases hQ0.lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 : π.map g {true} = 0 := by rw [mt, hπG', ← h]; simp
      have h2 := hac h1
      rw [mt] at h2
      rw [h2] at hνG
      simp at hνG
  have nt : π.map g {true} ≠ 0 := by rw [mt, hπG']; simpa using hQpos
  have nf : π.map g {false} ≠ 0 := by rw [mf, hπc]; simpa using hQlt
  rw [klDiv_eq_lintegral_klFun_of_ac hac, lintegral_fintype, Fintype.sum_bool,
    cm_rn_pt _ _ hac true nt, cm_rn_pt _ _ hac false nf, mt, mt, mf, mf, hνG', hπG', hνc, hπc,
    ← ENNReal.ofReal_div_of_pos hQpos, ← ENNReal.ofReal_div_of_pos (by linarith),
    ENNReal.toReal_ofReal (div_nonneg hP0 hQ0), ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith)),
    ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg hP0 hQ0)),
    ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg (by linarith) (by linarith))),
    ← ENNReal.ofReal_add (mul_nonneg (klFun_nonneg (div_nonneg hP0 hQ0)) hQ0)
      (mul_nonneg (klFun_nonneg (div_nonneg (by linarith) (by linarith))) (by linarith)),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hlog2.le)] at hKL2
  have t1 : klFun (P / Q) * Q = P * Real.log P - P * Real.log Q + Q - P := by
    rw [klFun_apply, Real.log_div (by linarith) hQpos.ne']
    field_simp; try ring
  have t2 : klFun ((1 - P) / (1 - Q)) * (1 - Q) =
      (1 - P) * Real.log (1 - P) - (1 - P) * Real.log (1 - Q) + (1 - Q) - (1 - P) := by
    have hq : (1 - Q) ≠ 0 := by linarith
    rw [klFun_apply]
    by_cases hp : 1 - P = 0
    · rw [hp]; simp
    · rw [Real.log_div hp hq]; field_simp; try ring
  rw [t1, t2] at hKL2
  have hb := Real.binEntropy_le_log_two (p := P)
  rw [Real.binEntropy] at hb
  simp only [Real.log_inv] at hb
  have hlq : Real.log Q ≤ 0 := Real.log_nonpos hQ0 hQ1
  have hlq' : Real.log (1 - Q) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h1P : 0 ≤ 1 - P := by linarith
  have key : Real.log 2 * (-2*K - 2) ≤ Real.log Q := by
    nlinarith [mul_nonneg h1P (neg_nonneg.2 hlq'), mul_le_mul_of_nonpos_right hPh hlq]
  rw [hπG', e, ← Real.exp_log hQpos]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 key)
