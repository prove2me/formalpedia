-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_two_step_env_rkB
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:01:42.918174+00:00
-- url     : https://prove2.me/submissions/4b956f8d-fff7-49d6-95a2-e10c401adfc9

import Mathlib

namespace OfflineStochMatch.Attenuation.RkRedProof

open intervalIntegral

/-- Exponential convexity along a segment, at a nonnegative scale `v`. -/
lemma exp_chord (v x y t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-(v * ((1 - t) * x + t * y))) ≤
      (1 - t) * Real.exp (-(v * x)) + t * Real.exp (-(v * y)) := by
  have h := convexOn_exp.2 (Set.mem_univ (-(v * x))) (Set.mem_univ (-(v * y)))
    (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul] at h
  have he : -(v * ((1 - t) * x + t * y)) = (1 - t) * -(v * x) + t * -(v * y) := by ring
  rw [he]; exact h

/-- Pointwise comparison of the `[0,1]` integrands. -/
lemma pw (a p κ kd r K K1 t v : ℝ) (hr : r = 1 - p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hκa : a ≤ κ)
    (hkd : kd ≤ κ) (hκ0 : 0 ≤ κ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hK : K = (1 - t) * κ + t * K1) (hKK1 : K ≤ K1) (hv0 : 0 ≤ v) :
    (1 - t) * (r * (a - κ * Real.exp (-(v * κ)))
        + (κ - a) * (Real.exp (-(v * K1)) * (1 + v * (r * κ)))
        - (κ - kd) * (v * Real.exp (-(v * κ)) * (1 + v * (r * κ))
            - r * (v * Real.exp (-(v * κ)))))
      + t * ((1 - v * (K1 - κ)) * (r * (a - κ * Real.exp (-(v * κ))))
        + (κ - a) * (Real.exp (-(v * K1)) * (1 + v * (r * κ)))
        - (κ - kd) * (v * Real.exp (-(v * K1)) * (1 + v * (r * κ))
            - r * (v * Real.exp (-(v * K1)))))
    ≤ (1 - v * (K - κ)) * (r * (a - κ * Real.exp (-(v * κ))))
        + (κ - a) * (Real.exp (-(v * K)) * (1 + v * (r * κ)))
        - (κ - kd) * (v * Real.exp (-(v * K)) * (1 + v * (r * κ))
            - r * (v * Real.exp (-(v * K)))) := by
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hch : Real.exp (-(v * K)) ≤ (1 - t) * Real.exp (-(v * κ)) + t * Real.exp (-(v * K1)) := by
    rw [hK]; exact exp_chord v κ K1 t ht0 ht1
  have hmono : Real.exp (-(v * K1)) ≤ Real.exp (-(v * K)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hc1 : 0 ≤ (κ - a) * (1 + v * (r * κ)) := by
    apply mul_nonneg (by linarith); have := mul_nonneg hv0 (mul_nonneg hr0 hκ0); linarith
  have hc2 : 0 ≤ (κ - kd) * (v * (1 + v * (r * κ)) - r * v) := by
    apply mul_nonneg (by linarith)
    have : v * (1 + v * (r * κ)) - r * v = p * v + r * κ * v ^ 2 := by rw [hr]; ring
    rw [this]
    nlinarith [mul_nonneg (mul_nonneg hr0 hκ0) (sq_nonneg v), mul_nonneg hp0 hv0]
  have hX : K - κ = t * (K1 - κ) := by rw [hK]; ring
  rw [hX]
  have e1 := mul_le_mul_of_nonneg_left hmono hc1
  have e2 := mul_le_mul_of_nonneg_left hch hc2
  nlinarith [e1, e2]

lemma comb4 (f1 f3 f4 f5 : ℝ → ℝ) (c d r : ℝ)
    (h1 : IntervalIntegrable f1 MeasureTheory.volume 0 1)
    (h3 : IntervalIntegrable f3 MeasureTheory.volume 0 1)
    (h4 : IntervalIntegrable f4 MeasureTheory.volume 0 1)
    (h5 : IntervalIntegrable f5 MeasureTheory.volume 0 1) :
    (∫ v in (0 : ℝ)..1, f1 v) + (c * (∫ v in (0 : ℝ)..1, f3 v)
      - d * ((∫ v in (0 : ℝ)..1, f4 v) - r * (∫ v in (0 : ℝ)..1, f5 v)))
    = ∫ v in (0 : ℝ)..1, (f1 v + c * f3 v - d * (f4 v - r * f5 v)) := by
  rw [intervalIntegral.integral_sub (h1.add (h3.const_mul c)) ((h4.sub (h5.const_mul r)).const_mul d),
    intervalIntegral.integral_add h1 (h3.const_mul c), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h4 (h5.const_mul r),
    intervalIntegral.integral_const_mul]
  ring

lemma cont_ii (f : ℝ → ℝ) (hf : Continuous f) (x y : ℝ) :
    IntervalIntegrable f MeasureTheory.volume x y := hf.intervalIntegrable x y

/-- Combined form of the `[0,1]` part of the expression at a general `K`. -/
lemma combK (a κ kd r K : ℝ) :
    (∫ v in (0 : ℝ)..1, (1 - v * (K - κ)) * (r * (a - κ * Real.exp (-(v * κ)))))
      + ((κ - a) * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * (r * κ)))
        - (κ - kd) * ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * (r * κ)))
          - r * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)))))
    = ∫ v in (0 : ℝ)..1, ((1 - v * (K - κ)) * (r * (a - κ * Real.exp (-(v * κ))))
        + (κ - a) * (Real.exp (-(v * K)) * (1 + v * (r * κ)))
        - (κ - kd) * (v * Real.exp (-(v * K)) * (1 + v * (r * κ))
            - r * (v * Real.exp (-(v * K))))) := by
  have := comb4 (fun v => (1 - v * (K - κ)) * (r * (a - κ * Real.exp (-(v * κ)))))
    (fun v => Real.exp (-(v * K)) * (1 + v * (r * κ)))
    (fun v => v * Real.exp (-(v * K)) * (1 + v * (r * κ)))
    (fun v => v * Real.exp (-(v * K))) (κ - a) (κ - kd) r
    (cont_ii _ (by fun_prop) 0 1) (cont_ii _ (by fun_prop) 0 1)
    (cont_ii _ (by fun_prop) 0 1) (cont_ii _ (by fun_prop) 0 1)
  simpa using this

/-- Combined form of the lower endpoint expression. -/
lemma combB (a κ kd r K1 : ℝ) :
    (∫ v in (0 : ℝ)..1, r * (a - κ * Real.exp (-(v * κ))))
      + ((κ - a) * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K1)) * (1 + v * (r * κ)))
        - (κ - kd) * ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * κ)) * (1 + v * (r * κ)))
          - r * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * κ)))))
    = ∫ v in (0 : ℝ)..1, (r * (a - κ * Real.exp (-(v * κ)))
        + (κ - a) * (Real.exp (-(v * K1)) * (1 + v * (r * κ)))
        - (κ - kd) * (v * Real.exp (-(v * κ)) * (1 + v * (r * κ))
            - r * (v * Real.exp (-(v * κ))))) := by
  have := comb4 (fun v => r * (a - κ * Real.exp (-(v * κ))))
    (fun v => Real.exp (-(v * K1)) * (1 + v * (r * κ)))
    (fun v => v * Real.exp (-(v * κ)) * (1 + v * (r * κ)))
    (fun v => v * Real.exp (-(v * κ))) (κ - a) (κ - kd) r
    (cont_ii _ (by fun_prop) 0 1) (cont_ii _ (by fun_prop) 0 1)
    (cont_ii _ (by fun_prop) 0 1) (cont_ii _ (by fun_prop) 0 1)
  simpa using this

/-- The `[0, p/2]` error term at `K` is at most `t` times its value at `K1`. -/
lemma err_le (a p κ r K K1 t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a)
    (hw : 0 ≤ r * (κ - a)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hX : K - κ = t * (K1 - κ)) :
    (∫ v in (0 : ℝ)..(p / 2), ((v * (K - κ)) ^ 2
          + 2 * ((v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4) * (K - κ))) * (r * (κ - a)))
      ≤ t * ∫ v in (0 : ℝ)..(p / 2), ((v * (K1 - κ)) ^ 2
          + 2 * ((v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4) * (K1 - κ))) * (r * (κ - a)) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith)
    (cont_ii _ (by fun_prop) _ _) (cont_ii _ (by fun_prop) _ _)
  intro v hv
  obtain ⟨hv0, hv1⟩ := hv
  have hv1' : v ≤ 1 := by linarith
  have hM : 0 ≤ v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4 := by
    have := mul_nonneg (mul_nonneg hv0 ha0) (sub_nonneg.2 hv1')
    nlinarith [sq_nonneg (v * a)]
  rw [hX]
  have hq : 0 ≤ (v * (K1 - κ)) ^ 2 * (t - t ^ 2) := by
    apply mul_nonneg (sq_nonneg _); nlinarith
  have hq2 := mul_nonneg hq hw
  nlinarith [hq2]

/-- The abstract K-reduction: the expression is bounded below by a convex combination of the
two endpoint expressions. -/
lemma red (a p κ kd r K K1 : ℝ) (hr : r = 1 - p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a)
    (hκa : a ≤ κ) (hkd : kd ≤ κ) (hK0 : κ ≤ K) (hKK1 : K ≤ K1)
    (hA : 0 ≤ (∫ v in (0 : ℝ)..1, (1 - v * (K1 - κ)) * (r * (a - κ * Real.exp (-(v * κ)))))
      - (∫ v in (0 : ℝ)..(p / 2), ((v * (K1 - κ)) ^ 2
          + 2 * ((v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4) * (K1 - κ))) * (r * (κ - a)))
      + ((κ - a) * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K1)) * (1 + v * (r * κ)))
        - (κ - kd) * ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K1)) * (1 + v * (r * κ)))
          - r * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K1))))))
    (hB : 0 ≤ (∫ v in (0 : ℝ)..1, r * (a - κ * Real.exp (-(v * κ))))
      + ((κ - a) * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K1)) * (1 + v * (r * κ)))
        - (κ - kd) * ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * κ)) * (1 + v * (r * κ)))
          - r * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * κ)))))) :
    0 ≤ (∫ v in (0 : ℝ)..1, (1 - v * (K - κ)) * (r * (a - κ * Real.exp (-(v * κ)))))
      - (∫ v in (0 : ℝ)..(p / 2), ((v * (K - κ)) ^ 2
          + 2 * ((v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4) * (K - κ))) * (r * (κ - a)))
      + ((κ - a) * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * (r * κ)))
        - (κ - kd) * ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * (r * κ)))
          - r * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by
  rcases eq_or_lt_of_le (hK0.trans hKK1) with h | h
  · have hKe : K = K1 := by linarith
    subst hKe; exact hA
  have hd : 0 < K1 - κ := by linarith
  set t := (K - κ) / (K1 - κ) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
  have hX : K - κ = t * (K1 - κ) := by rw [ht]; field_simp
  have hK : K = (1 - t) * κ + t * K1 := by linarith
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hw : 0 ≤ r * (κ - a) := mul_nonneg hr0 (by linarith)
  have hE := err_le a p κ r K K1 t hp0 hp1 ha0 hw ht0 ht1 hX
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (cont_ii _ (by fun_prop) 0 1) (cont_ii _ (by fun_prop) 0 1)
    (fun v hv => pw a p κ kd r K K1 t v hr hp0 hp1 hκa hkd (ha0.trans hκa) ht0 ht1 hK hKK1 hv.1)
  rw [intervalIntegral.integral_add (cont_ii _ (by fun_prop) 0 1) (cont_ii _ (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  rw [← combB a κ kd r K1] at hmono
  have hcA := combK a κ kd r K1
  have hcK := combK a κ kd r K
  rw [← hcA, ← hcK] at hmono
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) hB, mul_nonneg ht0 hA]

end OfflineStochMatch.Attenuation.RkRedProof

namespace OfflineStochMatch.Attenuation.RkBProof

open intervalIntegral

lemma bern_lo_nonneg (k u s w : ℝ) (hk : 0 ≤ k) (hu : 0 ≤ u) (hs : 0 ≤ s) (hw : 0 ≤ w) :
    0 ≤ (100800/1 : ℝ) * k ^ 0 * u ^ 7 * s ^ 0 * w ^ 3 +
      (183036/1 : ℝ) * k ^ 0 * u ^ 7 * s ^ 1 * w ^ 2 +
      (101472/1 : ℝ) * k ^ 0 * u ^ 7 * s ^ 2 * w ^ 1 +
      (19236/1 : ℝ) * k ^ 0 * u ^ 7 * s ^ 3 * w ^ 0 +
      (604800/1 : ℝ) * k ^ 1 * u ^ 6 * s ^ 0 * w ^ 3 +
      (1104852/1 : ℝ) * k ^ 1 * u ^ 6 * s ^ 1 * w ^ 2 +
      (617904/1 : ℝ) * k ^ 1 * u ^ 6 * s ^ 2 * w ^ 1 +
      (121002/1 : ℝ) * k ^ 1 * u ^ 6 * s ^ 3 * w ^ 0 +
      (1570800/1 : ℝ) * k ^ 2 * u ^ 5 * s ^ 0 * w ^ 3 +
      (2873879/1 : ℝ) * k ^ 2 * u ^ 5 * s ^ 1 * w ^ 2 +
      (1619885/1 : ℝ) * k ^ 2 * u ^ 5 * s ^ 2 * w ^ 1 +
      (1317947/4 : ℝ) * k ^ 2 * u ^ 5 * s ^ 3 * w ^ 0 +
      (2288160/1 : ℝ) * k ^ 3 * u ^ 4 * s ^ 0 * w ^ 3 +
      (4171375/1 : ℝ) * k ^ 3 * u ^ 4 * s ^ 1 * w ^ 2 +
      (2367895/1 : ℝ) * k ^ 3 * u ^ 4 * s ^ 2 * w ^ 1 +
      (2012785/4 : ℝ) * k ^ 3 * u ^ 4 * s ^ 3 * w ^ 0 +
      (2017904/1 : ℝ) * k ^ 4 * u ^ 3 * s ^ 0 * w ^ 3 +
      (3643090/1 : ℝ) * k ^ 4 * u ^ 3 * s ^ 1 * w ^ 2 +
      (2080403/1 : ℝ) * k ^ 4 * u ^ 3 * s ^ 2 * w ^ 1 +
      (929269/2 : ℝ) * k ^ 4 * u ^ 3 * s ^ 3 * w ^ 0 +
      (1076352/1 : ℝ) * k ^ 5 * u ^ 2 * s ^ 0 * w ^ 3 +
      (1909258/1 : ℝ) * k ^ 5 * u ^ 2 * s ^ 1 * w ^ 2 +
      (1094288/1 : ℝ) * k ^ 5 * u ^ 2 * s ^ 2 * w ^ 1 +
      (1033253/4 : ℝ) * k ^ 5 * u ^ 2 * s ^ 3 * w ^ 0 +
      (320580/1 : ℝ) * k ^ 6 * u ^ 1 * s ^ 0 * w ^ 3 +
      (552344/1 : ℝ) * k ^ 6 * u ^ 1 * s ^ 1 * w ^ 2 +
      (631643/2 : ℝ) * k ^ 6 * u ^ 1 * s ^ 2 * w ^ 1 +
      (316801/4 : ℝ) * k ^ 6 * u ^ 1 * s ^ 3 * w ^ 0 +
      (40772/1 : ℝ) * k ^ 7 * u ^ 0 * s ^ 0 * w ^ 3 +
      (66801/1 : ℝ) * k ^ 7 * u ^ 0 * s ^ 1 * w ^ 2 +
      (149663/4 : ℝ) * k ^ 7 * u ^ 0 * s ^ 2 * w ^ 1 +
      (80179/8 : ℝ) * k ^ 7 * u ^ 0 * s ^ 3 * w ^ 0 := by positivity

lemma bern_hi_nonneg (k u s w : ℝ) (hk : 0 ≤ k) (hu : 0 ≤ u) (hs : 0 ≤ s) (hw : 0 ≤ w) :
    0 ≤ (19236/1 : ℝ) * k ^ 0 * u ^ 7 * s ^ 0 * w ^ 3 +
      (13944/1 : ℝ) * k ^ 0 * u ^ 7 * s ^ 1 * w ^ 2 +
      (7980/1 : ℝ) * k ^ 0 * u ^ 7 * s ^ 2 * w ^ 1 +
      (13272/1 : ℝ) * k ^ 0 * u ^ 7 * s ^ 3 * w ^ 0 +
      (121002/1 : ℝ) * k ^ 1 * u ^ 6 * s ^ 0 * w ^ 3 +
      (108108/1 : ℝ) * k ^ 1 * u ^ 6 * s ^ 1 * w ^ 2 +
      (85260/1 : ℝ) * k ^ 1 * u ^ 6 * s ^ 2 * w ^ 1 +
      (101304/1 : ℝ) * k ^ 1 * u ^ 6 * s ^ 3 * w ^ 0 +
      (1317947/4 : ℝ) * k ^ 2 * u ^ 5 * s ^ 0 * w ^ 3 +
      (714071/2 : ℝ) * k ^ 2 * u ^ 5 * s ^ 1 * w ^ 2 +
      (348180/1 : ℝ) * k ^ 2 * u ^ 5 * s ^ 2 * w ^ 1 +
      (333312/1 : ℝ) * k ^ 2 * u ^ 5 * s ^ 3 * w ^ 0 +
      (2012785/4 : ℝ) * k ^ 3 * u ^ 4 * s ^ 0 * w ^ 3 +
      (1302565/2 : ℝ) * k ^ 3 * u ^ 4 * s ^ 1 * w ^ 2 +
      (738150/1 : ℝ) * k ^ 3 * u ^ 4 * s ^ 2 * w ^ 1 +
      (608580/1 : ℝ) * k ^ 3 * u ^ 4 * s ^ 3 * w ^ 0 +
      (929269/2 : ℝ) * k ^ 4 * u ^ 3 * s ^ 0 * w ^ 3 +
      (707404/1 : ℝ) * k ^ 4 * u ^ 3 * s ^ 1 * w ^ 2 +
      (897092/1 : ℝ) * k ^ 4 * u ^ 3 * s ^ 2 * w ^ 1 +
      (663740/1 : ℝ) * k ^ 4 * u ^ 3 * s ^ 3 * w ^ 0 +
      (1033253/4 : ℝ) * k ^ 5 * u ^ 2 * s ^ 0 * w ^ 3 +
      (911183/2 : ℝ) * k ^ 5 * u ^ 2 * s ^ 1 * w ^ 2 +
      (631865/1 : ℝ) * k ^ 5 * u ^ 2 * s ^ 2 * w ^ 1 +
      (431518/1 : ℝ) * k ^ 5 * u ^ 2 * s ^ 3 * w ^ 0 +
      (316801/4 : ℝ) * k ^ 6 * u ^ 1 * s ^ 0 * w ^ 3 +
      (159380/1 : ℝ) * k ^ 6 * u ^ 1 * s ^ 1 * w ^ 2 +
      (239461/1 : ℝ) * k ^ 6 * u ^ 1 * s ^ 2 * w ^ 1 +
      (154424/1 : ℝ) * k ^ 6 * u ^ 1 * s ^ 3 * w ^ 0 +
      (80179/8 : ℝ) * k ^ 7 * u ^ 0 * s ^ 0 * w ^ 3 +
      (45437/2 : ℝ) * k ^ 7 * u ^ 0 * s ^ 1 * w ^ 2 +
      (74813/2 : ℝ) * k ^ 7 * u ^ 0 * s ^ 2 * w ^ 1 +
      (23346/1 : ℝ) * k ^ 7 * u ^ 0 * s ^ 3 * w ^ 0 := by positivity

lemma N_nonneg (k p : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ -63*k^7*p^3 + 189*k^7*p^2 - 126*k^7*p - 228*k^6*p^3 + 630*k^6*p^2 - 222*k^6*p - 252*k^6 + 1750*k^5*p^3 - 5188*k^5*p^2 + 4144*k^5*p - 1200*k^5 - 6720*k^4*p^3 + 22820*k^4*p^2 - 20384*k^4*p + 5264*k^4 + 18900*k^3*p^3 - 68040*k^3*p^2 + 68040*k^3*p - 21840*k^3 - 49754*k^2*p^3 + 170908*k^2*p^2 - 175754*k^2*p + 58800*k^2 + 25200*k*p^3 - 168000*k*p^2 + 252000*k*p - 100800*k + 151200*p^2 - 238728*p + 100800 := by
  rcases le_total p (1 / 2) with h | h
  · have := bern_lo_nonneg k (1 - k) (2 * p) (1 - 2 * p) hk0 (by linarith) (by linarith) (by linarith)
    linarith
  · have := bern_hi_nonneg k (1 - k) (2 * p - 1) (2 - 2 * p) hk0 (by linarith) (by linarith) (by linarith)
    linarith

lemma int_poly7 (c0 c1 c2 c3 c4 c5 c6 c7 : ℝ) :
    ∫ v in (0:ℝ)..1, (c0 + c1 * v + c2 * v ^ 2 + c3 * v ^ 3 + c4 * v ^ 4 + c5 * v ^ 5 + c6 * v ^ 6
      + c7 * v ^ 7) = c0 + c1 / 2 + c2 / 3 + c3 / 4 + c4 / 5 + c5 / 6 + c6 / 7 + c7 / 8 := by
  have hc : ∀ n : ℕ, ∀ c : ℝ, IntervalIntegrable (fun v : ℝ => c * v ^ n) MeasureTheory.volume 0 1 :=
    fun n c => (by fun_prop : Continuous fun v : ℝ => c * v ^ n).intervalIntegrable 0 1
  have h1 : IntervalIntegrable (fun v : ℝ => c1 * v) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun v : ℝ => c1 * v).intervalIntegrable 0 1
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1) (hc 7 c7), integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1) (hc 6 c6),
    integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1) (hc 5 c5), integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1) (hc 4 c4),
    integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1) (hc 3 c3), integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1) (hc 2 c2),
    integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1) h1]
  have e1 : ∫ x in (0:ℝ)..1, c1 * x = c1 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  simp [integral_const_mul, integral_pow, e1]
  ring

lemma exp_neg_two (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 100 ≤ Real.exp (-x) ∧
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 := by
  have hx : |(-x)| ≤ 1 := by rw [abs_neg, abs_of_nonneg h0]; exact h1
  have h := Real.exp_bound hx (n := 5) (by norm_num)
  rw [abs_neg, abs_of_nonneg h0] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  constructor <;> nlinarith [h1, h2]

lemma pwB (a k kd p v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hka : a ≤ k) (hkd : kd ≤ k) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (1 - p) * (a - k * (1 - v * k + (v * k) ^ 2 / 2 - (v * k) ^ 3 / 6 + (v * k) ^ 4 / 24 + (v * k) ^ 5 / 100)) + (k - a) * (((1 - v + v ^ 2 / 2 - v ^ 3 / 6 + v ^ 4 / 24 - v ^ 5 / 100) * (1 - v * ((1 - p) * k))) * (1 + v * ((1 - p) * k))) - (k - kd) * (v * (1 - v * k + (v * k) ^ 2 / 2 - (v * k) ^ 3 / 6 + (v * k) ^ 4 / 24 + (v * k) ^ 5 / 100) * (1 + v * ((1 - p) * k)) - (1 - p) * (v * (1 - v * k + (v * k) ^ 2 / 2 - (v * k) ^ 3 / 6 + (v * k) ^ 4 / 24 + (v * k) ^ 5 / 100))) ≤ (1 - p) * (a - k * Real.exp (-(v * k))) + (k - a) * (Real.exp (-(v * (1 + (1 - p) * k))) * (1 + v * ((1 - p) * k))) - (k - kd) * (v * Real.exp (-(v * k)) * (1 + v * ((1 - p) * k)) - (1 - p) * (v * Real.exp (-(v * k)))) := by
  have hvk0 : 0 ≤ v * k := mul_nonneg hv0 hk0
  have hvk1 : v * k ≤ 1 := by nlinarith
  have hE1 := (exp_neg_two (v * k) hvk0 hvk1).2
  have hev := (exp_neg_two v hv0 hv1).1
  have hrk0 : 0 ≤ v * ((1 - p) * k) := mul_nonneg hv0 (mul_nonneg (by linarith) hk0)
  have hrk1 : v * ((1 - p) * k) ≤ 1 := by
    have : (1 - p) * k ≤ 1 := by nlinarith
    nlinarith
  have hL1 : 0 ≤ 1 - v + v ^ 2 / 2 - v ^ 3 / 6 + v ^ 4 / 24 - v ^ 5 / 100 := by
    have h4 : 0 ≤ v ^ 4 / 24 - v ^ 5 / 100 := by
      have : v ^ 5 ≤ v ^ 4 := by
        have := pow_le_pow_of_le_one hv0 hv1 (show 4 ≤ 5 by norm_num); exact this
      have : 0 ≤ v ^ 4 := by positivity
      linarith
    have h2 : 0 ≤ v ^ 2 / 2 - v ^ 3 / 6 := by
      have : v ^ 3 ≤ v ^ 2 := pow_le_pow_of_le_one hv0 hv1 (show 2 ≤ 3 by norm_num)
      have : 0 ≤ v ^ 2 := by positivity
      linarith
    linarith
  have hE2r : 1 - v * ((1 - p) * k) ≤ Real.exp (-(v * ((1 - p) * k))) := by
    have := Real.add_one_le_exp (-(v * ((1 - p) * k))); linarith
  have hsplit : Real.exp (-(v * (1 + (1 - p) * k))) =
      Real.exp (-v) * Real.exp (-(v * ((1 - p) * k))) := by
    rw [← Real.exp_add]; ring_nf
  have hE2 : ((1 - v + v ^ 2 / 2 - v ^ 3 / 6 + v ^ 4 / 24 - v ^ 5 / 100) * (1 - v * ((1 - p) * k))) ≤ Real.exp (-(v * (1 + (1 - p) * k))) := by
    rw [hsplit]
    exact mul_le_mul hev hE2r (by linarith) (Real.exp_pos _).le
  have hc1 : 0 ≤ (k - a) * (1 + v * ((1 - p) * k)) := mul_nonneg (by linarith) (by linarith)
  have hc2 : 0 ≤ (1 - p) * k + (k - kd) * (v * (1 + v * ((1 - p) * k)) - (1 - p) * v) := by
    have : v * (1 + v * ((1 - p) * k)) - (1 - p) * v = p * v + v * (v * ((1 - p) * k)) := by ring
    rw [this]
    have := mul_nonneg hp0 hv0
    have := mul_nonneg hv0 hrk0
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - p) hk0
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k - kd) (add_nonneg (mul_nonneg hp0 hv0) (mul_nonneg hv0 hrk0))]
  nlinarith [mul_nonneg hc1 (sub_nonneg.2 hE2), mul_nonneg hc2 (sub_nonneg.2 hE1)]

lemma polyB (a k kd p v : ℝ) :
    (1 - p) * (a - k * (1 - v * k + (v * k) ^ 2 / 2 - (v * k) ^ 3 / 6 + (v * k) ^ 4 / 24 + (v * k) ^ 5 / 100)) + (k - a) * (((1 - v + v ^ 2 / 2 - v ^ 3 / 6 + v ^ 4 / 24 - v ^ 5 / 100) * (1 - v * ((1 - p) * k))) * (1 + v * ((1 - p) * k))) - (k - kd) * (v * (1 - v * k + (v * k) ^ 2 / 2 - (v * k) ^ 3 / 6 + (v * k) ^ 4 / 24 + (v * k) ^ 5 / 100) * (1 + v * ((1 - p) * k)) - (1 - p) * (v * (1 - v * k + (v * k) ^ 2 / 2 - (v * k) ^ 3 / 6 + (v * k) ^ 4 / 24 + (v * k) ^ 5 / 100))) = (-p*(a - k)) + (a - k^2*p + k^2 - k*p - k + kd*p) * v + (a*k^2*p^2 - 2*a*k^2*p + a*k^2 - a/2 - k^3*p^2 + 5*k^3*p/2 - 3*k^3/2 + 2*k^2*p - k^2 - 2*k*kd*p + k*kd + k/2) * v ^ 2 + (-a*k^2*p^2 + 2*a*k^2*p - a*k^2 + a/6 - k^4*p/6 + k^4/6 + k^3*p^2 - 7*k^3*p/2 + 2*k^3 + 3*k^2*kd*p/2 - k^2*kd - k/6) * v ^ 3 + (a*k^2*p^2/2 - a*k^2*p + a*k^2/2 - a/24 + k^5*p/24 - k^5/24 + 2*k^4*p/3 - k^4/2 - 2*k^3*kd*p/3 + k^3*kd/2 - k^3*p^2/2 + k^3*p - k^3/2 + k/24) * v ^ 4 + (-a*k^2*p^2/6 + a*k^2*p/3 - a*k^2/6 + a/100 + k^6*p/100 - k^6/100 - 5*k^5*p/24 + k^5/6 + 5*k^4*kd*p/24 - k^4*kd/6 + k^3*p^2/6 - k^3*p/3 + k^3/6 - k/100) * v ^ 5 + (k^2*(25*a*p^2 - 50*a*p + 25*a + 19*k^4*p - 25*k^4 - 19*k^3*kd*p + 25*k^3*kd - 25*k*p^2 + 50*k*p - 25*k)/600) * v ^ 6 + (-k^2*(p - 1)*(a*p - a - k^5 + k^4*kd - k*p + k)/100) * v ^ 7 := by ring

lemma Q_split (a k kd p : ℝ) : ((-p*(a - k)) + (a - k^2*p + k^2 - k*p - k + kd*p) / 2 + (a*k^2*p^2 - 2*a*k^2*p + a*k^2 - a/2 - k^3*p^2 + 5*k^3*p/2 - 3*k^3/2 + 2*k^2*p - k^2 - 2*k*kd*p + k*kd + k/2) / 3 + (-a*k^2*p^2 + 2*a*k^2*p - a*k^2 + a/6 - k^4*p/6 + k^4/6 + k^3*p^2 - 7*k^3*p/2 + 2*k^3 + 3*k^2*kd*p/2 - k^2*kd - k/6) / 4 + (a*k^2*p^2/2 - a*k^2*p + a*k^2/2 - a/24 + k^5*p/24 - k^5/24 + 2*k^4*p/3 - k^4/2 - 2*k^3*kd*p/3 + k^3*kd/2 - k^3*p^2/2 + k^3*p - k^3/2 + k/24) / 5 + (-a*k^2*p^2/6 + a*k^2*p/3 - a*k^2/6 + a/100 + k^6*p/100 - k^6/100 - 5*k^5*p/24 + k^5/6 + 5*k^4*kd*p/24 - k^4*kd/6 + k^3*p^2/6 - k^3*p/3 + k^3/6 - k/100) / 6 + (k^2*(25*a*p^2 - 50*a*p + 25*a + 19*k^4*p - 25*k^4 - 19*k^3*kd*p + 25*k^3*kd - 25*k*p^2 + 50*k*p - 25*k)/600) / 7 + (-k^2*(p - 1)*(a*p - a - k^5 + k^4*kd - k*p + k)/100) / 8) = (k^7*p/800 - k^7/800 + 13*k^6*p/2100 - 4*k^6/525 - 19*k^5*p/720 + 7*k^5/360 + 11*k^4*p/120 - 7*k^4/120 - 8077*k^3*p^2/50400 + 2827*k^3*p/25200 - 3877*k^3/50400 + k^2*p/6 + k^2/6 + k*p/2 - 221*k/600) + (8077*k^2*p^2/50400 - 8077*k^2*p/25200 + 8077*k^2/50400 - p + 221/600) * a + (-k^6*p/800 + k^6/800 - 19*k^5*p/4200 + k^5/168 + 5*k^4*p/144 - k^4/36 - 2*k^3*p/15 + k^3/10 + 3*k^2*p/8 - k^2/4 - 2*k*p/3 + k/3 + p/2) * kd := by ring

lemma Q_key (k p : ℝ) : 100800 * (k * p + 2) * (k^7*p/800 - k^7/800 + 13*k^6*p/2100 - 4*k^6/525 - 19*k^5*p/720 + 7*k^5/360 + 11*k^4*p/120 - 7*k^4/120 - 8077*k^3*p^2/50400 + 2827*k^3*p/25200 - 3877*k^3/50400 + k^2*p/6 + k^2/6 + k*p/2 - 221*k/600) + 100800 * (8077*k^2*p^2/50400 - 8077*k^2*p/25200 + 8077*k^2/50400 - p + 221/600) * (2 * k)
          + 100800 * (k * p + 2) * (-k^6*p/800 + k^6/800 - 19*k^5*p/4200 + k^5/168 + 5*k^4*p/144 - k^4/36 - 2*k^3*p/15 + k^3/10 + 3*k^2*p/8 - k^2/4 - 2*k*p/3 + k/3 + p/2) * (k + p * k ^ 2 / 2 - k ^ 2) = k ^ 2 * (-63*k^7*p^3 + 189*k^7*p^2 - 126*k^7*p - 228*k^6*p^3 + 630*k^6*p^2 - 222*k^6*p - 252*k^6 + 1750*k^5*p^3 - 5188*k^5*p^2 + 4144*k^5*p - 1200*k^5 - 6720*k^4*p^3 + 22820*k^4*p^2 - 20384*k^4*p + 5264*k^4 + 18900*k^3*p^3 - 68040*k^3*p^2 + 68040*k^3*p - 21840*k^3 - 49754*k^2*p^3 + 170908*k^2*p^2 - 175754*k^2*p + 58800*k^2 + 25200*k*p^3 - 168000*k*p^2 + 252000*k*p - 100800*k + 151200*p^2 - 238728*p + 100800) := by ring

lemma Q_nonneg (a k kd p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hk0 : 0 < k) (hk1 : k ≤ 1)
    (ha : a * (k * p + 2) = 2 * k) (hkd : kd = k + p * k ^ 2 / 2 - k ^ 2) :
    0 ≤ (-p*(a - k)) + (a - k^2*p + k^2 - k*p - k + kd*p) / 2 + (a*k^2*p^2 - 2*a*k^2*p + a*k^2 - a/2 - k^3*p^2 + 5*k^3*p/2 - 3*k^3/2 + 2*k^2*p - k^2 - 2*k*kd*p + k*kd + k/2) / 3 + (-a*k^2*p^2 + 2*a*k^2*p - a*k^2 + a/6 - k^4*p/6 + k^4/6 + k^3*p^2 - 7*k^3*p/2 + 2*k^3 + 3*k^2*kd*p/2 - k^2*kd - k/6) / 4 + (a*k^2*p^2/2 - a*k^2*p + a*k^2/2 - a/24 + k^5*p/24 - k^5/24 + 2*k^4*p/3 - k^4/2 - 2*k^3*kd*p/3 + k^3*kd/2 - k^3*p^2/2 + k^3*p - k^3/2 + k/24) / 5 + (-a*k^2*p^2/6 + a*k^2*p/3 - a*k^2/6 + a/100 + k^6*p/100 - k^6/100 - 5*k^5*p/24 + k^5/6 + 5*k^4*kd*p/24 - k^4*kd/6 + k^3*p^2/6 - k^3*p/3 + k^3/6 - k/100) / 6 + (k^2*(25*a*p^2 - 50*a*p + 25*a + 19*k^4*p - 25*k^4 - 19*k^3*kd*p + 25*k^3*kd - 25*k*p^2 + 50*k*p - 25*k)/600) / 7 + (-k^2*(p - 1)*(a*p - a - k^5 + k^4*kd - k*p + k)/100) / 8 := by
  rw [Q_split]
  have hpos : 0 < 100800 * (k * p + 2) := by nlinarith
  apply (mul_nonneg_iff_of_pos_left hpos).1
  have e : 100800 * (k * p + 2) * ((k^7*p/800 - k^7/800 + 13*k^6*p/2100 - 4*k^6/525 - 19*k^5*p/720 + 7*k^5/360 + 11*k^4*p/120 - 7*k^4/120 - 8077*k^3*p^2/50400 + 2827*k^3*p/25200 - 3877*k^3/50400 + k^2*p/6 + k^2/6 + k*p/2 - 221*k/600) + (8077*k^2*p^2/50400 - 8077*k^2*p/25200 + 8077*k^2/50400 - p + 221/600) * a + (-k^6*p/800 + k^6/800 - 19*k^5*p/4200 + k^5/168 + 5*k^4*p/144 - k^4/36 - 2*k^3*p/15 + k^3/10 + 3*k^2*p/8 - k^2/4 - 2*k*p/3 + k/3 + p/2) * kd)
        = 100800 * (k * p + 2) * (k^7*p/800 - k^7/800 + 13*k^6*p/2100 - 4*k^6/525 - 19*k^5*p/720 + 7*k^5/360 + 11*k^4*p/120 - 7*k^4/120 - 8077*k^3*p^2/50400 + 2827*k^3*p/25200 - 3877*k^3/50400 + k^2*p/6 + k^2/6 + k*p/2 - 221*k/600) + 100800 * (8077*k^2*p^2/50400 - 8077*k^2*p/25200 + 8077*k^2/50400 - p + 221/600) * (a * (k * p + 2))
          + 100800 * (k * p + 2) * (-k^6*p/800 + k^6/800 - 19*k^5*p/4200 + k^5/168 + 5*k^4*p/144 - k^4/36 - 2*k^3*p/15 + k^3/10 + 3*k^2*p/8 - k^2/4 - 2*k*p/3 + k/3 + p/2) * kd := by ring
  rw [e, ha, hkd, Q_key]
  exact mul_nonneg (sq_nonneg k) (N_nonneg k p hk0.le hk1 hp0 hp1)

lemma intB (a k kd p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hk0 : 0 < k) (hk1 : k ≤ 1)
    (hka : a ≤ k) (hkdk : kd ≤ k) (ha : a * (k * p + 2) = 2 * k) (hkd : kd = k + p * k ^ 2 / 2 - k ^ 2) :
    0 ≤ ∫ v in (0 : ℝ)..1, ((1 - p) * (a - k * Real.exp (-(v * k))) + (k - a) * (Real.exp (-(v * (1 + (1 - p) * k))) * (1 + v * ((1 - p) * k))) - (k - kd) * (v * Real.exp (-(v * k)) * (1 + v * ((1 - p) * k)) - (1 - p) * (v * Real.exp (-(v * k))))) := by
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) 0 1) (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (fun v hv => pwB a k kd p v hp0 hp1 hk0.le hk1 hka hkdk hv.1 hv.2)
  have hpoly : (∫ v in (0 : ℝ)..1, ((1 - p) * (a - k * (1 - v * k + (v * k) ^ 2 / 2 - (v * k) ^ 3 / 6 + (v * k) ^ 4 / 24 + (v * k) ^ 5 / 100)) + (k - a) * (((1 - v + v ^ 2 / 2 - v ^ 3 / 6 + v ^ 4 / 24 - v ^ 5 / 100) * (1 - v * ((1 - p) * k))) * (1 + v * ((1 - p) * k))) - (k - kd) * (v * (1 - v * k + (v * k) ^ 2 / 2 - (v * k) ^ 3 / 6 + (v * k) ^ 4 / 24 + (v * k) ^ 5 / 100) * (1 + v * ((1 - p) * k)) - (1 - p) * (v * (1 - v * k + (v * k) ^ 2 / 2 - (v * k) ^ 3 / 6 + (v * k) ^ 4 / 24 + (v * k) ^ 5 / 100))))) = (-p*(a - k)) + (a - k^2*p + k^2 - k*p - k + kd*p) / 2 + (a*k^2*p^2 - 2*a*k^2*p + a*k^2 - a/2 - k^3*p^2 + 5*k^3*p/2 - 3*k^3/2 + 2*k^2*p - k^2 - 2*k*kd*p + k*kd + k/2) / 3 + (-a*k^2*p^2 + 2*a*k^2*p - a*k^2 + a/6 - k^4*p/6 + k^4/6 + k^3*p^2 - 7*k^3*p/2 + 2*k^3 + 3*k^2*kd*p/2 - k^2*kd - k/6) / 4 + (a*k^2*p^2/2 - a*k^2*p + a*k^2/2 - a/24 + k^5*p/24 - k^5/24 + 2*k^4*p/3 - k^4/2 - 2*k^3*kd*p/3 + k^3*kd/2 - k^3*p^2/2 + k^3*p - k^3/2 + k/24) / 5 + (-a*k^2*p^2/6 + a*k^2*p/3 - a*k^2/6 + a/100 + k^6*p/100 - k^6/100 - 5*k^5*p/24 + k^5/6 + 5*k^4*kd*p/24 - k^4*kd/6 + k^3*p^2/6 - k^3*p/3 + k^3/6 - k/100) / 6 + (k^2*(25*a*p^2 - 50*a*p + 25*a + 19*k^4*p - 25*k^4 - 19*k^3*kd*p + 25*k^3*kd - 25*k*p^2 + 50*k*p - 25*k)/600) / 7 + (-k^2*(p - 1)*(a*p - a - k^5 + k^4*kd - k*p + k)/100) / 8 := by
    rw [intervalIntegral.integral_congr (g := fun v => (-p*(a - k)) + (a - k^2*p + k^2 - k*p - k + kd*p) * v + (a*k^2*p^2 - 2*a*k^2*p + a*k^2 - a/2 - k^3*p^2 + 5*k^3*p/2 - 3*k^3/2 + 2*k^2*p - k^2 - 2*k*kd*p + k*kd + k/2) * v ^ 2 + (-a*k^2*p^2 + 2*a*k^2*p - a*k^2 + a/6 - k^4*p/6 + k^4/6 + k^3*p^2 - 7*k^3*p/2 + 2*k^3 + 3*k^2*kd*p/2 - k^2*kd - k/6) * v ^ 3 + (a*k^2*p^2/2 - a*k^2*p + a*k^2/2 - a/24 + k^5*p/24 - k^5/24 + 2*k^4*p/3 - k^4/2 - 2*k^3*kd*p/3 + k^3*kd/2 - k^3*p^2/2 + k^3*p - k^3/2 + k/24) * v ^ 4 + (-a*k^2*p^2/6 + a*k^2*p/3 - a*k^2/6 + a/100 + k^6*p/100 - k^6/100 - 5*k^5*p/24 + k^5/6 + 5*k^4*kd*p/24 - k^4*kd/6 + k^3*p^2/6 - k^3*p/3 + k^3/6 - k/100) * v ^ 5 + (k^2*(25*a*p^2 - 50*a*p + 25*a + 19*k^4*p - 25*k^4 - 19*k^3*kd*p + 25*k^3*kd - 25*k*p^2 + 50*k*p - 25*k)/600) * v ^ 6 + (-k^2*(p - 1)*(a*p - a - k^5 + k^4*kd - k*p + k)/100) * v ^ 7) (fun v _ => polyB a k kd p v)]
    exact int_poly7 _ _ _ _ _ _ _ _
  rw [hpoly] at hmono
  exact (Q_nonneg a k kd p hp0 hp1 hk0 hk1 ha hkd).trans hmono

end OfflineStochMatch.Attenuation.RkBProof

open OfflineStochMatch.Attenuation.RkRedProof OfflineStochMatch.Attenuation.RkBProof

theorem solution (a p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha0 : 1 / 100000 < a) (ha1 : a ≤ Real.exp (-(p / 2))) :
    0 ≤ (∫ v in (0 : ℝ)..1, (1 - p) * (a - a / (1 - p * a / 2) * Real.exp (-(v * (a / (1 - p * a / 2))))))
      + ((a / (1 - p * a / 2) - a) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * (1 + (1 - p) * (a / (1 - p * a / 2))))) * (1 + v * ((1 - p) * (a / (1 - p * a / 2)))))
          - (a / (1 - p * a / 2) - a * (1 - a) / (1 - p * a / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * (a / (1 - p * a / 2)))) * (1 + v * ((1 - p) * (a / (1 - p * a / 2)))))
              - (1 - p) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * (a / (1 - p * a / 2))))))) := by
  have hapos : 0 < a := lt_trans (by norm_num) ha0
  have hexp : Real.exp (-(p / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ha1' : a ≤ 1 := ha1.trans hexp
  have hq : 0 < 1 - p * a / 2 := by nlinarith
  have hq1 : 1 - p * a / 2 ≤ 1 := by nlinarith
  have hκa : a ≤ a / (1 - p * a / 2) := by
    rw [le_div_iff₀ hq]; nlinarith
  have hkd : a * (1 - a) / (1 - p * a / 2) ^ 2 ≤ a / (1 - p * a / 2) := by
    rw [div_le_div_iff₀ (by positivity) hq]
    have : a * (1 - a) ≤ a * (1 - p * a / 2) := by
      apply mul_le_mul_of_nonneg_left _ hapos.le; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hq.le]
  have hA1 : a * (1 + p / 2) ≤ 1 := by
    have h1 : p / 2 + 1 ≤ Real.exp (p / 2) := Real.add_one_le_exp _
    have h2 : Real.exp (-(p / 2)) * Real.exp (p / 2) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : a * (1 + p / 2) ≤ Real.exp (-(p / 2)) * Real.exp (p / 2) := by
      apply mul_le_mul ha1 (by linarith) (by linarith) (Real.exp_pos _).le
    linarith
  have hk1 : a / (1 - p * a / 2) ≤ 1 := by
    rw [div_le_one hq]; nlinarith
  have hk0 : 0 < a / (1 - p * a / 2) := div_pos hapos hq
  have hκq : a / (1 - p * a / 2) * (1 - p * a / 2) = a := div_mul_cancel₀ _ hq.ne'
  have hrel : a * (a / (1 - p * a / 2) * p + 2) = 2 * (a / (1 - p * a / 2)) := by
    linear_combination (-2) * hκq
  have hkdE : a * (1 - a) / (1 - p * a / 2) ^ 2 = a / (1 - p * a / 2)
      + p * (a / (1 - p * a / 2)) ^ 2 / 2 - (a / (1 - p * a / 2)) ^ 2 := by
    rw [div_eq_iff (by positivity)]
    linear_combination (-((1 - p * a / 2) + p * (a / (1 - p * a / 2) * (1 - p * a / 2) + a) / 2
      - (a / (1 - p * a / 2) * (1 - p * a / 2) + a))) * hκq
  rw [combB a (a / (1 - p * a / 2)) (a * (1 - a) / (1 - p * a / 2) ^ 2) (1 - p)
    (1 + (1 - p) * (a / (1 - p * a / 2)))]
  exact intB a (a / (1 - p * a / 2)) (a * (1 - a) / (1 - p * a / 2) ^ 2) p hp0 hp1 hk0 hk1 hκa hkd
    hrel hkdE
