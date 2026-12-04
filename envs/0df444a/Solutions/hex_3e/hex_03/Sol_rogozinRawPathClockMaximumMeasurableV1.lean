-- Prove2me | solution 1 for rogozinRawPathClockMaximumMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:04:51.379149+00:00
-- url     : https://prove2.me/submissions/9746890f-21f4-41d9-80cc-5e1a36d74322

import Theorems.hex_e2.hex_23.Thm_Kyprianou_Ch03_expClockRationalBetweenV1
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private noncomputable def rbDelta (n : ℕ) : NNReal := ((n : NNReal)+1)⁻¹

private lemma rbDeltaPos (n : ℕ) : 0 < rbDelta n := by
  unfold rbDelta
  positivity

private lemma rbDeltaSmall (e : ℝ) (he : 0 < e) :
    ∃ n : ℕ, (rbDelta n : ℝ) < e := by
  obtain ⟨n,hn⟩ := exists_nat_gt e⁻¹
  refine ⟨n,?_⟩
  have hn' : e⁻¹ < (n:ℝ)+1 := by linarith
  have hpos : 0 < (n:ℝ)+1 := by positivity
  have hProd : 1 < ((n:ℝ)+1)*e := by
    apply (div_lt_iff₀ he).mp
    simpa only [one_div] using hn'
  change ↑(((n:NNReal)+1)⁻¹ : NNReal) < e
  rw [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  have hd : (1:ℝ)/((n:ℝ)+1) < e := (div_lt_iff₀ hpos).2 (by simpa only [mul_comm] using hProd)
  simpa only [one_div] using hd

private lemma rbRightBall (f : NNReal → ℝ) (t : NNReal)
    (hR : ContinuousWithinAt f (Ici t) t)
    (D : ENNReal) (h : D < ENNReal.ofReal (f t)) :
    ∃ e : ℝ, 0 < e ∧ ∀ r : NNReal, t ≤ r → dist r t < e →
      D < ENNReal.ofReal (f r) := by
  have hc : Tendsto (fun x => ENNReal.ofReal (f x)) (𝓝[Ici t] t) (𝓝 (ENNReal.ofReal (f t))) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto).comp (show Tendsto f _ _ from hR)
  obtain ⟨e,he,hS⟩ := Metric.mem_nhdsWithin_iff.mp (hc.eventually (lt_mem_nhds h))
  exact ⟨e,he,fun r hr hd => hS ⟨hd,hr⟩⟩

theorem solution :
    ∃ G : NNReal × (NNReal → ℝ) → ENNReal,
      Measurable G ∧ ∀ (t : NNReal) (f : NNReal → ℝ),
        (∀ s : NNReal, ContinuousWithinAt f (Ici s) s) →
        BddAbove (f '' Iic t) →
        G (t,f) = ENNReal.ofReal (sSup (f '' Iic t)) := by
  let Q (q : ℚ) := (q:ℝ).toNNReal
  let D (n : ℕ) (z : NNReal × (NNReal → ℝ)) : ENNReal :=
    ⨆ q : ℚ, if Q q < z.1 + rbDelta n then ENNReal.ofReal (z.2 (Q q)) else 0
  let G (z : NNReal × (NNReal → ℝ)) := ⨅ n : ℕ, D n z
  refine ⟨G, ?_, ?_⟩
  · unfold G D
    apply Measurable.iInf
    intro n
    apply Measurable.iSup
    intro q
    apply Measurable.ite (measurableSet_lt measurable_const (measurable_fst.add_const _))
    · exact ((measurable_pi_apply (Q q)).comp measurable_snd).ennreal_ofReal
    · exact measurable_const
  intro t f hR hB
  let M := sSup (f '' Iic t)
  have hLe (s : NNReal) (hs : s ≤ t) : f s ≤ M := le_csSup hB (mem_image_of_mem _ hs)
  have hUpper (eps : ℝ) (heps : 0 < eps) : G (t,f) ≤ ENNReal.ofReal (M+eps) := by
    have hev : ∀ᶠ r in 𝓝[Ici t] t, f r < M+eps :=
      (hR t).eventually (gt_mem_nhds (by linarith [hLe t le_rfl]))
    obtain ⟨e,he,hS⟩ := Metric.mem_nhdsWithin_iff.mp hev
    obtain ⟨n,hn⟩ := rbDeltaSmall e he
    apply (iInf_le (fun j => D j (t,f)) n).trans
    apply iSup_le
    intro q
    split_ifs with hq
    · apply ENNReal.ofReal_le_ofReal
      by_cases ht : Q q ≤ t
      · linarith [hLe _ ht]
      · have htq : t ≤ Q q := le_of_lt (lt_of_not_ge ht)
        have hh : dist (Q q) t < e := by
          change dist ((Q q:NNReal):ℝ) (t:ℝ) < e
          rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast htq))]
          have hq' : (Q q:ℝ) < (t:ℝ) + (rbDelta n:ℝ) := by exact_mod_cast hq
          linarith
        exact (hS ⟨hh, htq⟩).le
    · exact zero_le
  have hLim : Tendsto (fun eps : ℝ => ENNReal.ofReal (M+eps)) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (ENNReal.ofReal M)) := by
    have hC : ContinuousAt (fun eps : ℝ => ENNReal.ofReal (M+eps)) 0 :=
      ENNReal.continuous_ofReal.continuousAt.comp (continuous_const.add continuous_id).continuousAt
    simpa only [add_zero] using hC.tendsto.mono_left
      (show 𝓝[Ioi (0:ℝ)] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hTop : G (t,f) ≤ ENNReal.ofReal M := by
    apply ge_of_tendsto hLim
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact hUpper eps heps
  have hFin : G (t,f) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hTop
  have hLow (s : NNReal) (hs : s ≤ t) : ENNReal.ofReal (f s) ≤ G (t,f) := by
    apply le_iInf
    intro n
    by_contra! hlt
    obtain ⟨e,he,hB⟩ := rbRightBall f s (hR s) _ hlt
    let v : NNReal := min (t+rbDelta n) (s+e.toNNReal)
    have hsv : s < v := lt_min (lt_of_le_of_lt hs (lt_add_of_pos_right _ (rbDeltaPos n)))
      (lt_add_of_pos_right _ (Real.toNNReal_pos.mpr he))
    obtain ⟨q,hqs,hqv⟩ := (Kyprianou.Ch03.expClockRationalBetweenV1 (s:WithTop NNReal) v).mp
      (WithTop.coe_lt_coe.mpr hsv)
    have hsQ : s ≤ Q q := (WithTop.coe_lt_coe.mp hqs).le
    have hqt : Q q < t+rbDelta n := hqv.trans_le (min_le_left _ _)
    have hd : dist (Q q) s < e := by
      change dist ((Q q:NNReal):ℝ) (s:ℝ) < e
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hsQ))]
      have hr : Q q < s+e.toNNReal := hqv.trans_le (min_le_right _ _)
      have r : (Q q:ℝ) < (s:ℝ) + (e.toNNReal:ℝ) := by exact_mod_cast hr
      rw [Real.coe_toNNReal _ he.le] at r
      linarith
    have H := hB _ hsQ hd
    have H' : ENNReal.ofReal (f (Q q)) ≤ D n (t,f) := by
      unfold D
      calc
        _ = (if Q q < t+rbDelta n then ENNReal.ofReal (f (Q q)) else 0) :=
          (if_pos hqt).symm
        _ ≤ _ := le_iSup (fun j : ℚ =>
          if Q j < t+rbDelta n then ENNReal.ofReal (f (Q j)) else 0) q
    exact (not_lt_of_ge H') H
  refine le_antisymm hTop ?_
  have hh : M ≤ (G (t,f)).toReal := by
    apply csSup_le ⟨f 0,mem_image_of_mem _ (zero_le : (0:NNReal) ≤ t)⟩
    intro y hy
    obtain ⟨s,hs,rfl⟩ := hy
    have hl := hLow s hs
    rw [← ENNReal.ofReal_toReal hFin] at hl
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hl
  simpa only [ENNReal.ofReal_toReal hFin] using ENNReal.ofReal_le_ofReal hh
