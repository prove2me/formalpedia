-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P28.thermalNoiseDependentBoundGap
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:34:32.613391+00:00
-- url     : https://prove2.me/submissions/a01b2530-c7cf-4837-a163-1d10e0864ffb

import Definitions.hex_ce.hex_27.Def_QAlgorithms_Papers_Independent_Bridge50_P28

noncomputable section

open Filter

open scoped BigOperators NNReal ENNReal Topology

open QAlgorithms.RealRegisters (Hilbert)

open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsTraceClass IsTraceClassChannel)

open QAlgorithms.Papers.Independent.Frontier18.P18
  (operatorCoeff boundedOperator)

open QAlgorithms.Papers.Independent.Claimed50.P35
  (traceClassChannelPower tracePair)

open QAlgorithms.Papers.Independent.Gap48.P26 (weightedPhotonExpectation)

open QAlgorithms.Papers.Independent.Claimed50.P39 (g)

open QAlgorithms.Papers.Independent.Bridge50.P28

lemma gP_pos_form (x : ℝ) (hx : 0 < x) :
    g x = Real.log (x + 1) + x * Real.log (1 + 1 / x) := by
  unfold g
  have : 1 + 1 / x = (x + 1) / x := by field_simp
  rw [this, Real.log_div (by positivity) hx.ne']
  ring

lemma gP_hasDeriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt g (Real.log (x + 1) - Real.log x) x := by
  have h1 : HasDerivAt (fun x : ℝ => x + 1) 1 x := (hasDerivAt_id x).add_const 1
  have h2 := (h1.mul (h1.log (by linarith)))
  have h3 := (hasDerivAt_id x).mul ((hasDerivAt_id x).log hx.ne')
  have h4 := h2.sub h3
  have hd : 1 * Real.log (x + 1) + (x + 1) * (1 / (x + 1)) -
      (1 * Real.log (id x) + id x * (1 / id x)) = Real.log (x + 1) - Real.log x := by
    simp only [id]; field_simp; ring
  rw [hd] at h4
  exact h4

/-- key concavity inequality: for X>0, a>1. -/
lemma gP_key (X a : ℝ) (hX : 0 < X) (ha : 1 < a) :
    Real.log (X + a) - Real.log (X + a - 1) < (1 / a) * (Real.log (X + a) - Real.log X) := by
  have hw0 : (0:ℝ) < 1 / a := by apply div_pos one_pos; linarith
  have hw1 : (0:ℝ) < 1 - 1 / a := by rw [sub_pos, div_lt_one (by linarith)]; exact ha
  have hc := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 hX)
    (Set.mem_Ioi.2 (show (0:ℝ) < X + a by linarith)) (show X ≠ X + a by intro h; linarith)
    hw0 hw1 (by ring)
  have he : (1 / a) • X + (1 - 1 / a) • (X + a) = X + a - 1 := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [he] at hc
  simp only [smul_eq_mul] at hc
  nlinarith

theorem gapLemma (Y : ℝ) (hY : 0 < Y) :
    Tendsto (thermalBoundGapNats Y) atTop (𝓝 (Y * Real.log (1 + Y⁻¹))) ∧
    Y * Real.log (1 + Y⁻¹) < 1 ∧
    (∀ X : ℝ, 0 < X → ∃ d : ℝ,
      HasDerivAt (thermalBoundGapNats Y) d X ∧ 0 < d) ∧
    (∀ X : ℝ, 0 < X →
      thermalBoundGapNats Y X < Y * Real.log (1 + Y⁻¹)) := by
  set a := Y + 1 with ha_def
  have ha : 1 < a := by linarith
  have ha0 : 0 < a := by linarith
  -- limit
  have hlim : Tendsto (thermalBoundGapNats Y) atTop (𝓝 (Y * Real.log (1 + Y⁻¹))) := by
    have hh := Real.tendsto_mul_log_one_add_div_atTop 1
    have t1 : Tendsto (fun X : ℝ => X / a) atTop atTop :=
      tendsto_id.atTop_div_const ha0
    have t2 : Tendsto (fun X : ℝ => X + Y) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have hT := ((hh.comp t1).sub (hh.comp t2)).add_const (g Y - Real.log a)
    have hval : (1:ℝ) - 1 + (g Y - Real.log a) = Y * Real.log (1 + Y⁻¹) := by
      rw [gP_pos_form Y hY, ha_def, one_div]; ring
    rw [hval] at hT
    apply hT.congr'
    filter_upwards [eventually_gt_atTop 0] with X hX
    simp only [Function.comp, thermalBoundGapNats]
    rw [gP_pos_form (X / a) (div_pos hX ha0), gP_pos_form (X + Y) (by linarith)]
    have : X / a + 1 = (X + a) / a := by field_simp
    rw [this, Real.log_div (by linarith) ha0.ne', show X + Y + 1 = X + a by rw [ha_def]; ring]
    ring
  -- (ii)
  have h2 : Y * Real.log (1 + Y⁻¹) < 1 := by
    have hu : 0 < Y⁻¹ := inv_pos.2 hY
    have := Real.log_lt_sub_one_of_pos (x := 1 + Y⁻¹) (by linarith) (by linarith)
    have : Y * Real.log (1 + Y⁻¹) < Y * Y⁻¹ := by
      apply mul_lt_mul_of_pos_left _ hY; linarith
    rwa [mul_inv_cancel₀ hY.ne'] at this
  -- (iii)
  have hder : ∀ X : ℝ, 0 < X → HasDerivAt (thermalBoundGapNats Y)
      ((Real.log (X / a + 1) - Real.log (X / a)) * (1 / a) -
        (Real.log (X + Y + 1) - Real.log (X + Y))) X := by
    intro X hX
    have d1 := (gP_hasDeriv (X / a) (by positivity)).comp X ((hasDerivAt_id X).div_const a)
    have d2 := (gP_hasDeriv (X + Y) (by linarith)).comp X ((hasDerivAt_id X).add_const Y)
    have := (d1.sub d2).add_const (g Y)
    rw [mul_one] at this
    have e : thermalBoundGapNats Y =
        (fun x => ((g ∘ fun x => id x / a) - g ∘ fun x => id x + Y) x + g Y) := by
      funext x; simp [thermalBoundGapNats, ha_def]
    rw [e]; exact this
  have hpos : ∀ X : ℝ, 0 < X → 0 <
      ((Real.log (X / a + 1) - Real.log (X / a)) * (1 / a) -
        (Real.log (X + Y + 1) - Real.log (X + Y))) := by
    intro X hX
    have k := gP_key X a hX ha
    have e1 : Real.log (X / a + 1) - Real.log (X / a) = Real.log (X + a) - Real.log X := by
      rw [show X / a + 1 = (X + a) / a by field_simp, Real.log_div (by linarith) ha0.ne',
        Real.log_div hX.ne' ha0.ne']; ring
    have e2 : X + Y + 1 = X + a := by rw [ha_def]; ring
    have e3 : X + Y = X + a - 1 := by rw [ha_def]; ring
    rw [e1, e2, e3]; nlinarith
  have h3 : ∀ X : ℝ, 0 < X → ∃ d : ℝ,
      HasDerivAt (thermalBoundGapNats Y) d X ∧ 0 < d :=
    fun X hX => ⟨_, hder X hX, hpos X hX⟩
  -- (iv)
  have hmono : StrictMonoOn (thermalBoundGapNats Y) (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro x hx; exact (hder x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hder x hx).deriv]; exact hpos x hx
  have h4 : ∀ X : ℝ, 0 < X → thermalBoundGapNats Y X < Y * Real.log (1 + Y⁻¹) := by
    intro X hX
    have hlt : thermalBoundGapNats Y X < thermalBoundGapNats Y (X + 1) :=
      hmono hX (by simp; linarith) (by linarith)
    have hle : thermalBoundGapNats Y (X + 1) ≤ Y * Real.log (1 + Y⁻¹) := by
      apply ge_of_tendsto hlim
      filter_upwards [eventually_ge_atTop (X + 1)] with t ht
      exact hmono.monotoneOn (by simp; linarith) (by simp; linarith) ht
    linarith
  exact ⟨hlim, h2, h3, h4⟩

theorem solution
    (lam NE N : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hNE : 0 ≤ NE) (hN : 0 ≤ N) :
    (0 < (1 - lam) * NE →
      thermalUpperBoundBits lam NE N - coherentSignalRateBits lam NE N ≤
        ((1 - lam) * NE * Real.log (1 + ((1 - lam) * NE)⁻¹)) / Real.log 2) ∧
    ((1 - lam) * NE = 0 →
      thermalUpperBoundBits lam NE N - coherentSignalRateBits lam NE N = 0) := by
  have hX : 0 ≤ lam * N := mul_nonneg hlam0 hN
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : thermalUpperBoundBits lam NE N - coherentSignalRateBits lam NE N =
      thermalBoundGapNats ((1 - lam) * NE) (lam * N) / Real.log 2 := by
    unfold thermalUpperBoundBits coherentSignalRateBits thermalBoundGapNats
    rw [add_comm (lam * N)]
    ring
  rw [key]
  refine ⟨fun hY => ?_, fun hY => ?_⟩
  · apply div_le_div_of_nonneg_right _ hl2.le
    rcases hX.lt_or_eq with hX' | hX'
    · exact ((gapLemma _ hY).2.2.2 _ hX').le
    · rw [← hX']
      simp only [thermalBoundGapNats, zero_div, g]
      simp
      apply mul_nonneg hY.le
      apply Real.log_nonneg
      have := inv_pos.2 hY
      rw [mul_inv] at this
      linarith
  · rw [hY]
    simp [thermalBoundGapNats, g]
end
