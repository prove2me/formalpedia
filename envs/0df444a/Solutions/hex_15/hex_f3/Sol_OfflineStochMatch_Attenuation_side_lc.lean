-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:26:15.818593+00:00
-- url     : https://prove2.me/submissions/95b5abff-c3fc-45c3-b3a5-24ff4f32ad86
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_c0.hex_24.Thm_OfflineStochMatch_Attenuation_side_lc_cstar

namespace OfflineStochMatch.Attenuation.CstarAux

open intervalIntegral

noncomputable def I (i : ℕ) (K : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, v ^ i * Real.exp (-(v * K))

lemma int_exp_en0 (K Θ : ℝ) (k : ℕ) :
    ∫ v in (0:ℝ)..1, Real.exp (-(v * K)) * ∑ i ∈ Finset.range k, (v * Θ) ^ i / (i.factorial : ℝ) =
      ∑ i ∈ Finset.range k, Θ ^ i / (i.factorial : ℝ) * I i K := by
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    exact (by fun_prop : Continuous fun v : ℝ =>
      Real.exp (-(v * K)) * ((v * Θ) ^ i / (i.factorial : ℝ))).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  unfold I
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only
  rw [mul_pow]; ring

lemma int_exp_en1 (K Θ : ℝ) (k : ℕ) :
    ∫ v in (0:ℝ)..1, v * Real.exp (-(v * K)) * ∑ i ∈ Finset.range k, (v * Θ) ^ i / (i.factorial : ℝ) =
      ∑ i ∈ Finset.range k, Θ ^ i / (i.factorial : ℝ) * I (i + 1) K := by
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    exact (by fun_prop : Continuous fun v : ℝ =>
      v * Real.exp (-(v * K)) * ((v * Θ) ^ i / (i.factorial : ℝ))).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  unfold I
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only
  rw [mul_pow, pow_succ]; ring

/-- derivative of the exponential-type polynomial `Σ_{i ≤ m} t^i/i! g_i`. -/
lemma epoly_hasDerivAt (g : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun t => ∑ i ∈ Finset.range (m + 1), t ^ i / (i.factorial : ℝ) * g i)
      (∑ i ∈ Finset.range m, t ^ i / (i.factorial : ℝ) * g (i + 1)) t := by
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const _ _
  | succ m ih =>
    have hterm : HasDerivAt (fun t => t ^ (m + 1) / ((m + 1).factorial : ℝ) * g (m + 1))
        (t ^ m / (m.factorial : ℝ) * g (m + 1)) t := by
      have h1 := ((hasDerivAt_pow (m + 1) t).div_const ((m + 1).factorial : ℝ)).mul_const (g (m + 1))
      refine h1.congr_deriv ?_
      rw [Nat.factorial_succ]; push_cast
      have : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have := ih.add hterm
    simp only [Finset.sum_range_succ] at this ⊢
    exact this

lemma I_nonneg (i : ℕ) (K : ℝ) : 0 ≤ I i K := by
  unfold I
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro v hv; exact mul_nonneg (pow_nonneg hv.1 _) (Real.exp_pos _).le

lemma I_succ_le (i : ℕ) (K : ℝ) : I (i + 1) K ≤ I i K := by
  unfold I
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact (by fun_prop : Continuous fun v : ℝ => v ^ (i + 1) * Real.exp (-(v * K))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun v : ℝ => v ^ i * Real.exp (-(v * K))).intervalIntegrable _ _
  intro v hv
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hv.1 _) hv.2

/-- The `c`-dependent part of the local condition, as a polynomial in `c`. -/
noncomputable def LCc (A S T R K : ℝ) (m : ℕ) (c : ℝ) : ℝ :=
  -(1 + A) * (∑ i ∈ Finset.range (m + 2), (c * R) ^ i / (i.factorial : ℝ) * I i K)
    + S * (∑ i ∈ Finset.range (m + 2), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1) K)
    - c * T * (∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1) K)

lemma LCc_antitone (A S T R K : ℝ) (m : ℕ) (hS0 : 0 ≤ S) (hSA : S ≤ A) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    AntitoneOn (LCc A S T R K m) (Set.Ici 0) := by
  have hd : ∀ c, HasDerivAt (LCc A S T R K m)
      (R * (-(1 + A) * (∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1) K)
        + S * (∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K)
        - c * T * (∑ i ∈ Finset.range m, (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K))
        - T * (∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1) K)) c := by
    intro c
    have hcR : HasDerivAt (fun c : ℝ => c * R) R c := by
      simpa using (hasDerivAt_id c).mul_const R
    have h1 := (epoly_hasDerivAt (fun i => I i K) (m + 1) (c * R)).comp c hcR
    have h2 := (epoly_hasDerivAt (fun i => I (i + 1) K) (m + 1) (c * R)).comp c hcR
    have h3 := (epoly_hasDerivAt (fun i => I (i + 1) K) m (c * R)).comp c hcR
    have h3' := ((hasDerivAt_id c).mul_const T).mul h3
    unfold LCc
    refine (((h1.const_mul (-(1 + A))).add (h2.const_mul S)).sub h3').congr_deriv ?_
    simp only [Function.comp, id]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact fun c _ => (hd c).continuousAt.continuousWithinAt
  · exact fun c _ => (hd c).differentiableAt.differentiableWithinAt
  · intro c hc
    rw [interior_Ici] at hc
    rw [(hd c).deriv]
    have hc0 : 0 ≤ c := le_of_lt hc
    set P := ∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1) K
    have hP : 0 ≤ P := Finset.sum_nonneg fun i _ =>
      mul_nonneg (by positivity) (I_nonneg _ _)
    have hX : ∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K ≤ P :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (I_succ_le _ _) (by positivity)
    have hY : 0 ≤ ∑ i ∈ Finset.range m, (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (I_nonneg _ _)
    have hX0 : 0 ≤ ∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (I_nonneg _ _)
    have h1 : S * (∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K) ≤ S * P :=
      mul_le_mul_of_nonneg_left hX hS0
    have h2 : 0 ≤ c * T * (∑ i ∈ Finset.range m, (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K) :=
      mul_nonneg (mul_nonneg hc0 hT) hY
    have h3 : -(1 + A) * P + S * P ≤ 0 := by nlinarith
    have h4 : 0 ≤ T * P := mul_nonneg hT hP
    nlinarith [mul_le_mul_of_nonneg_left (show -(1 + A) * P +
      S * (∑ i ∈ Finset.range (m + 1), (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K)
      - c * T * (∑ i ∈ Finset.range m, (c * R) ^ i / (i.factorial : ℝ) * I (i + 1 + 1) K) ≤ 0 by linarith) hR]

end OfflineStochMatch.Attenuation.CstarAux

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.CstarAux in
theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (c : ℝ) (n : ℕ)
    (hn : 2 ≤ n) (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (hc0 : 0 < c) (hc1 : c ≤ 1) (K Θ : ℝ)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hΘn : Θ ≤ (n : ℝ) - 1)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) +
      (1 - c) * ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)) ≤ 1) :
    0 ≤ 1 - (1 + ∑ f ∈ D, a f) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      + (∑ f ∈ D, a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range n, (v * Θ) ^ i / (i.factorial : ℝ))
      - c * (∑ f ∈ D, (1 - p f) * (a f * (1 - a f) / (1 - p f * a f / 2) ^ 2)) *
          (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) *
            ∑ i ∈ Finset.range (n - 1), (v * Θ) ^ i / (i.factorial : ℝ))
      + ∑ f ∈ D, (1 - p f) * a f *
          ∫ v in (0 : ℝ)..1,
            ∑ F ∈ (D.erase f).powerset.filter (fun F => F.card < n - 1),
              (∏ g ∈ F, v * (1 - p g) * a g) * ∏ g ∈ D.erase f \ F, (1 - v * a g) := by
  -- basic per-edge facts
  have hfacts : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ 1 ∧ 0 < 1 - p f * a f / 2 := by
    intro f hf
    obtain ⟨h0, h1⟩ := ha f hf
    have h1' : a f ≤ 1 := h1.trans (Real.exp_le_one_iff.2 (by linarith [(hp f hf).1]))
    refine ⟨h0, h1', ?_⟩
    nlinarith [(hp f hf).1, (hp f hf).2]
  set R := ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)) with hRdef
  set A := ∑ f ∈ D, a f with hA
  set S := ∑ f ∈ D, a f * (1 - a f) / (1 - p f * a f / 2) ^ 2 with hS
  set T := ∑ f ∈ D, (1 - p f) * (a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) with hT
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun f hf => by
    obtain ⟨h0, -, hq⟩ := hfacts f hf
    exact mul_nonneg (by linarith [(hp f hf).2]) (div_nonneg h0 hq.le)
  have hkd : ∀ f ∈ D, 0 ≤ a f * (1 - a f) / (1 - p f * a f / 2) ^ 2 ∧
      a f * (1 - a f) / (1 - p f * a f / 2) ^ 2 ≤ a f := by
    intro f hf
    obtain ⟨h0, h1, hq⟩ := hfacts f hf
    refine ⟨div_nonneg (mul_nonneg h0 (by linarith)) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have : 1 - a f ≤ (1 - p f * a f / 2) ^ 2 := by
      nlinarith [mul_nonneg h0 (sub_nonneg.2 (hp f hf).2), sq_nonneg (p f * a f)]
    nlinarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun f hf => (hkd f hf).1
  have hSA : S ≤ A := Finset.sum_le_sum fun f hf => (hkd f hf).2
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun f hf =>
    mul_nonneg (by linarith [(hp f hf).2]) (hkd f hf).1
  -- the critical c
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set cs : ℝ := if R ≤ ((m + 2 : ℕ) : ℝ) - 1 then 1 else (((m + 2 : ℕ) : ℝ) - 1) / R with hcs
  have hccs : c ≤ cs ∧ (1 - cs) * R ≤ (1 - c) * R := by
    have hle : c ≤ cs := by
      by_cases h : R ≤ ((m + 2 : ℕ) : ℝ) - 1
      · rw [hcs, if_pos h]; exact hc1
      · rw [hcs, if_neg h]
        push Not at h
        have hRp : 0 < R := lt_of_le_of_lt (by push_cast; linarith) h
        rw [le_div_iff₀ hRp]; rw [hΘ] at hΘn; linarith
    exact ⟨hle, by nlinarith⟩
  have key := side_lc_cstar D a p (m + 2) hn hp ha R cs K (cs * R) rfl rfl hK rfl
    (by linarith [hccs.2])
  rw [hΘ]
  rw [int_exp_en0, int_exp_en1, int_exp_en1] at key ⊢
  have hmono := LCc_antitone A S T R K m hS0 hSA hT0 hR0 (Set.mem_Ici.2 hc0.le)
    (Set.mem_Ici.2 (hc0.le.trans hccs.1)) hccs.1
  unfold LCc at hmono
  simp only [show m + 2 - 1 = m + 1 by omega] at key ⊢
  linarith
