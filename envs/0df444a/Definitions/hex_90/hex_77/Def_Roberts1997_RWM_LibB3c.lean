-- Prove2me | Definitions.hex_90.hex_77.Def_Roberts1997_RWM_LibB3c
-- name    : Roberts1997_RWM_LibB3c
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:35:54.967612+00:00
-- url     : https://prove2.me/theorems/9077e562-a4d6-5734-91d5-5d2a780fefb3
-- title:
--   Library: L1 convergence of the one-step drift and variance
-- statement:
--   Proved one-step drift and variance convergence for the random walk Metropolis chain (the analytic heart of Theorem 1.1 of Roberts–Gelman–Gilks 1997, replacing Lemma 2.6). Let $\mu_n(x)$ and $v_n(x)$ be the one-step mean and variance of the first-coordinate increment from $x\in\mathbb R^n$, $h=h(l)$ the speed, and $r>0$. Then
--
--   $$\int_{\{|x_1|<r\}}\Bigl|n\,\mu_n(x)-\tfrac12h\,(\log f)'(x_1)\Bigr|\,\pi_n(dx)\to0,\qquad \int_{\{|x_1|<r\}}\bigl|n\,v_n(x)-h\bigr|\,\pi_n(dx)\to0 .$$
--
--   Moreover $|\mu_n(x)|\le C_r/n$ on $\{|x_1|\le r\}$ and $0\le v_n\le\sigma_n^2$; $\mu_n$ and $v_n$ are measurable. The drift is computed by Stein's identity and an anti-concentration argument for the Gaussian part of the log acceptance ratio; this avoids the uniform derivative control that the printed proof of Lemma 2.6 tacitly needs.
--
--   **Formalization Note** Helpers are in `Roberts1997.RWM.B3`.
-- source:
--   Roberts, Gelman, Gilks (1997), Ann. Appl. Probab. 7(1) 110-120, https://doi.org/10.1214/aoap/1034625254, Section 2 (proof of Theorem 1.1); Ethier-Kurtz (1986) Ch. 7 Thm 4.1

import Definitions.hex_0f.hex_ad.Def_Roberts1997_RWM_LibB3b
import Definitions.hex_9c.hex_ca.Def_Roberts1997_RWM_Characteristics
import Definitions.hex_58.hex_7e.Def_Roberts1997_RWM_LibB1
import Definitions.hex_eb.hex_46.Def_Roberts1997_RWM_LibB2


namespace Roberts1997.RWM.B3

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

lemma good_common (hf : IsRegularTarget f) {l : ℝ} (hl : 0 < l) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y, |logD2 f y| ≤ K) {m : ℕ} (hm : 1 ≤ m) (x : Fin (m + 1) → ℝ) {η : ℝ}
    (hηI : η ≤ fisherI f / 2) (hR : |Rn f (m + 1) x - fisherI f| ≤ η)
    (hE : remE f (m + 1) l x ≤ η) (σ : ℝ) (hσ : σ = Real.sqrt (sigmaSq (m + 1) l)) :
    σ = l / Real.sqrt m ∧ σ ^ 2 = l ^ 2 / m ∧
    ((m + 1 : ℕ) : ℝ) * σ ^ 2 = l ^ 2 + l ^ 2 / m ∧ ((m + 1 : ℕ) : ℝ) * σ ^ 2 ≤ 2 * l ^ 2 ∧
    0 < ∑ j : Fin m, (σ * logD f (x j.succ)) ^ 2 ∧
    Real.sqrt (l ^ 2 * fisherI f / 2) ≤ Real.sqrt (∑ j : Fin m, (σ * logD f (x j.succ)) ^ 2) ∧
    0 < Real.sqrt (l ^ 2 * fisherI f / 2) ∧
    0 ≤ (∑ j : Fin m, ∫ z, |rem2 f (x j.succ) (σ * z)| ∂(gaussianReal 0 1)) +
          Real.sqrt (2 * ∑ j : Fin m, (σ ^ 2 * logD2 f (x j.succ) / 2) ^ 2) ∧
    (∑ j : Fin m, ∫ z, |rem2 f (x j.succ) (σ * z)| ∂(gaussianReal 0 1)) +
          Real.sqrt (2 * ∑ j : Fin m, (σ ^ 2 * logD2 f (x j.succ) / 2) ^ 2)
        ≤ η + l ^ 2 * K / Real.sqrt m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := good_facts hl hm x hK0 hK σ hσ
  have hI := fisherI_pos hf
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hNσ : ((m + 1 : ℕ) : ℝ) * σ ^ 2 = l ^ 2 + l ^ 2 / m := by
    rw [h2]; push_cast; field_simp
  have hRI : fisherI f / 2 ≤ Rn f (m + 1) x := by
    have := (abs_le.1 hR).1; linarith
  have hrem0 : 0 ≤ ∑ j : Fin m, ∫ z, |rem2 f (x j.succ) (σ * z)| ∂(gaussianReal 0 1) :=
    Finset.sum_nonneg (fun j _ => integral_nonneg (fun z => abs_nonneg _))
  refine ⟨h1, h2, hNσ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hNσ]
    have : l ^ 2 / m ≤ l ^ 2 := div_le_self (sq_nonneg l) hm1
    linarith
  · rw [h3]; have : 0 < Rn f (m + 1) x := by linarith
    positivity
  · rw [h3]; apply Real.sqrt_le_sqrt
    have := mul_le_mul_of_nonneg_left hRI (sq_nonneg l)
    linarith
  · apply Real.sqrt_pos.2; positivity
  · positivity
  · rw [h5]; linarith

lemma frac_le {X S M : ℝ} (hX0 : 0 ≤ X) (hXS : X ≤ S) (hS : 0 < S) (hM : 0 ≤ M) :
    X * (M / S) ≤ M := by
  rw [mul_div_assoc', div_le_iff₀ hS]
  exact mul_le_mul_of_nonneg_right hXS hM |>.trans_eq (mul_comm _ _)

lemma drift_pt2 (hf : IsRegularTarget f) {l : ℝ} (hl : 0 < l) {K1 K Cr : ℝ} (hK10 : 0 ≤ K1)
    (hK1 : ∀ y h : ℝ, |Real.log (f (y + h)) - Real.log (f y) - logD f y * h| ≤ K1 * h ^ 2)
    (hK0 : 0 ≤ K) (hK : ∀ y, |logD2 f y| ≤ K) (hCr0 : 0 ≤ Cr)
    {m : ℕ} (hm : 1 ≤ m) (x : Fin (m + 1) → ℝ) (hc : |logD f (x 0)| ≤ Cr) {η : ℝ}
    (hηI : η ≤ fisherI f / 2) (hR : |Rn f (m + 1) x - fisherI f| ≤ η)
    (hE : remE f (m + 1) l x ≤ η) (δ : ℝ) (hδ : 0 < δ) :
    |((m + 1 : ℕ) : ℝ) * stepMean f (m + 1) l x -
        l ^ 2 * Phi (-(l * Real.sqrt (fisherI f)) / 2) * logD f (x 0)|
      ≤ 4 * K1 * l ^ 2 * (l / Real.sqrt m) +
        2 * l ^ 2 * Cr * (((l / Real.sqrt m) * Cr + (η + l ^ 2 * K / Real.sqrt m)) +
          2 * δ / Real.sqrt (l ^ 2 * fisherI f / 2) +
          ((l / Real.sqrt m) * Cr + (η + l ^ 2 * K / Real.sqrt m)) / δ) +
        Cr * (l ^ 2 / m) +
        Cr * l ^ 2 * (|psi (-(l ^ 2 * Sn f (m + 1) x) / 2) (l ^ 2 * Rn f (m + 1) x) -
            2 * Phi (-(l * Real.sqrt (fisherI f)) / 2)| +
          |Phi ((-(l ^ 2 * Sn f (m + 1) x) / 2) / Real.sqrt (l ^ 2 * Rn f (m + 1) x)) -
            Phi (-(l * Real.sqrt (fisherI f)) / 2)|) := by
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = Real.sqrt (sigmaSq (m + 1) l) := ⟨_, rfl⟩
  obtain ⟨hσe, hσ2, hNσ, hNσle, hv, hsv, hsv0, hE0, hEle⟩ :=
    good_common hf hl hK0 hK hm x hηI hR hE σ hσdef
  obtain ⟨_, _, hveq, hmueq, _, _⟩ := good_facts hl hm x hK0 hK σ hσdef
  have dp := drift_pt hf hK10 hK1 m l x σ hσdef hv δ hδ
  set E := (∑ j : Fin m, ∫ z, |rem2 f (x j.succ) (σ * z)| ∂(gaussianReal 0 1)) +
          Real.sqrt (2 * ∑ j : Fin m, (σ ^ 2 * logD2 f (x j.succ) / 2) ^ 2) with hEdef
  set v := ∑ j : Fin m, (σ * logD f (x j.succ)) ^ 2 with hvdef
  set mu := ∑ j : Fin m, σ ^ 2 * logD2 f (x j.succ) / 2 with hmudef
  set sv0 := Real.sqrt (l ^ 2 * fisherI f / 2)
  set Φ0 := Phi (-(l * Real.sqrt (fisherI f)) / 2)
  set c := logD f (x 0)
  set s := σ * c with hs
  set ψ := psi mu v with hψd
  set Φ' := Phi (mu / Real.sqrt v) with hΦd
  set N : ℝ := ((m + 1 : ℕ) : ℝ)
  have hN0 : 0 < N := by positivity
  have hσ0 : 0 ≤ σ := by rw [hσdef]; exact Real.sqrt_nonneg _
  have hsabs : |s| ≤ σ * Cr := by
    rw [hs, abs_mul, abs_of_nonneg hσ0]; exact mul_le_mul_of_nonneg_left hc hσ0
  set t := (l / Real.sqrt m) * Cr + (η + l ^ 2 * K / Real.sqrt m) with ht
  have hσC : σ * Cr = l / Real.sqrt m * Cr := by rw [hσe]
  have hst : |s| + E ≤ t := by rw [ht, ← hσC]; linarith
  have hsvpos : 0 < Real.sqrt v := lt_of_lt_of_le hsv0 hsv
  set Q := (|s| + E) + 2 * δ / Real.sqrt v + (|s| + E) / δ
  set T := t + 2 * δ / sv0 + t / δ
  have hQ0 : 0 ≤ Q := by positivity
  have hQT : Q ≤ T := by
    have a1 : 2 * δ / Real.sqrt v ≤ 2 * δ / sv0 :=
      div_le_div_of_nonneg_left (by positivity) hsv0 hsv
    have a2 : (|s| + E) / δ ≤ t / δ := div_le_div_of_nonneg_right hst hδ.le
    linarith
  have hT0 : 0 ≤ T := hQ0.trans hQT

  have h1 : |N * stepMean f (m + 1) l x - N * (σ * s * (ψ - Φ'))| ≤
      4 * K1 * l ^ 2 * (l / Real.sqrt m) + 2 * l ^ 2 * Cr * T := by
    rw [← mul_sub, abs_mul, abs_of_pos hN0, ← hσe]
    have hsQ : |s| * Q ≤ σ * Cr * T :=
      (mul_le_mul_of_nonneg_right hsabs hQ0).trans (mul_le_mul_of_nonneg_left hQT (by positivity))
    calc N * |stepMean f (m + 1) l x - σ * s * (ψ - Φ')|
        ≤ N * (σ * (2 * (K1 * σ ^ 2) + |s| * Q)) := mul_le_mul_of_nonneg_left dp hN0.le
      _ ≤ N * (σ * (2 * (K1 * σ ^ 2) + σ * Cr * T)) := by gcongr
      _ = 2 * K1 * σ * (N * σ ^ 2) + (N * σ ^ 2) * (Cr * T) := by ring
      _ ≤ 2 * K1 * σ * (2 * l ^ 2) + (2 * l ^ 2) * (Cr * T) := by
          gcongr
      _ = 4 * K1 * l ^ 2 * σ + 2 * l ^ 2 * Cr * T := by ring

  have hψ := psi_mem mu v
  have hΦ := Phi_mem (mu / Real.sqrt v)
  have hψΦ : |ψ - Φ'| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h2 : |N * (σ * s * (ψ - Φ')) - l ^ 2 * Φ0 * c| ≤
      Cr * (l ^ 2 / m) + Cr * l ^ 2 * (|ψ - 2 * Φ0| + |Φ' - Φ0|) := by
    have e1 : N * (σ * s * (ψ - Φ')) - l ^ 2 * Φ0 * c =
        c * ((N * σ ^ 2 - l ^ 2) * (ψ - Φ') + l ^ 2 * ((ψ - 2 * Φ0) - (Φ' - Φ0))) := by
      rw [hs]; ring
    rw [e1, hNσ, add_sub_cancel_left, abs_mul]
    have e2 : |l ^ 2 / m * (ψ - Φ') + l ^ 2 * ((ψ - 2 * Φ0) - (Φ' - Φ0))| ≤
        l ^ 2 / m + l ^ 2 * (|ψ - 2 * Φ0| + |Φ' - Φ0|) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left hψΦ (by positivity)).trans_eq (mul_one _)
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    calc |c| * _ ≤ Cr * (l ^ 2 / m + l ^ 2 * (|ψ - 2 * Φ0| + |Φ' - Φ0|)) :=
          mul_le_mul hc e2 (abs_nonneg _) hCr0
      _ = _ := by ring
  have hmu' : mu = -(l ^ 2 * Sn f (m + 1) x) / 2 := hmueq
  have hv' : v = l ^ 2 * Rn f (m + 1) x := hveq
  have h12 := abs_sub_le (N * stepMean f (m + 1) l x) (N * (σ * s * (ψ - Φ'))) (l ^ 2 * Φ0 * c)
  rw [← hmu', ← hv', ← hψd, ← hΦd]
  linarith

lemma var_pt2 (hf : IsRegularTarget f) {l : ℝ} (hl : 0 < l) {K1 K Cr C : ℝ} (hK10 : 0 ≤ K1)
    (hK1 : ∀ y h : ℝ, |Real.log (f (y + h)) - Real.log (f y) - logD f y * h| ≤ K1 * h ^ 2)
    (hK0 : 0 ≤ K) (hK : ∀ y, |logD2 f y| ≤ K) (hCr0 : 0 ≤ Cr)
    {m : ℕ} (hm : 1 ≤ m) (x : Fin (m + 1) → ℝ) (hc : |logD f (x 0)| ≤ Cr)
    (hsm : |stepMean f (m + 1) l x| ≤ C / ((m + 1 : ℕ) : ℝ)) {η : ℝ}
    (hηI : η ≤ fisherI f / 2) (hR : |Rn f (m + 1) x - fisherI f| ≤ η)
    (hE : remE f (m + 1) l x ≤ η) :
    |((m + 1 : ℕ) : ℝ) * stepVar f (m + 1) l x - 2 * l ^ 2 * Phi (-(l * Real.sqrt (fisherI f)) / 2)|
      ≤ 2 * l ^ 2 * (2 * ((l / Real.sqrt m) * Cr) + 3 * (K1 * (l ^ 2 / m)) +
          (η + l ^ 2 * K / Real.sqrt m)) + l ^ 2 / m +
        l ^ 2 * |psi (-(l ^ 2 * Sn f (m + 1) x) / 2) (l ^ 2 * Rn f (m + 1) x) -
            2 * Phi (-(l * Real.sqrt (fisherI f)) / 2)| + C ^ 2 / m := by
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = Real.sqrt (sigmaSq (m + 1) l) := ⟨_, rfl⟩
  obtain ⟨hσe, hσ2, hNσ, hNσle, hv, _, _, hE0, hEle⟩ :=
    good_common hf hl hK0 hK hm x hηI hR hE σ hσdef
  obtain ⟨_, _, hveq, hmueq, _, _⟩ := good_facts hl hm x hK0 hK σ hσdef
  have vp := var_pt hf hK10 hK1 m l x σ hσdef hv
  set E := (∑ j : Fin m, ∫ z, |rem2 f (x j.succ) (σ * z)| ∂(gaussianReal 0 1)) +
          Real.sqrt (2 * ∑ j : Fin m, (σ ^ 2 * logD2 f (x j.succ) / 2) ^ 2) with hEdef
  set v := ∑ j : Fin m, (σ * logD f (x j.succ)) ^ 2 with hvdef
  set mu := ∑ j : Fin m, σ ^ 2 * logD2 f (x j.succ) / 2 with hmudef
  set Φ0 := Phi (-(l * Real.sqrt (fisherI f)) / 2)
  set ψ := psi mu v with hψd
  set N : ℝ := ((m + 1 : ℕ) : ℝ)
  have hN0 : 0 < N := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hσ0 : 0 ≤ σ := by rw [hσdef]; exact Real.sqrt_nonneg _
  have hsabs : |σ * logD f (x 0)| ≤ σ * Cr := by
    rw [abs_mul, abs_of_nonneg hσ0]; exact mul_le_mul_of_nonneg_left hc hσ0
  set J := 2 * ((l / Real.sqrt m) * Cr) + 3 * (K1 * (l ^ 2 / m)) + (η + l ^ 2 * K / Real.sqrt m)
    with hJ
  have hσC : σ * Cr = l / Real.sqrt m * Cr := by rw [hσe]
  have hin : 2 * |σ * logD f (x 0)| + 3 * (K1 * σ ^ 2) + E ≤ J := by
    rw [hJ, ← hσ2, ← hσC]; linarith
  have hJ0 : 0 ≤ J := le_trans (by positivity) hin
  have h1 : |N * stepSq f (m + 1) l x - N * (σ ^ 2 * ψ)| ≤ 2 * l ^ 2 * J := by
    rw [← mul_sub, abs_mul, abs_of_pos hN0]
    calc N * |stepSq f (m + 1) l x - σ ^ 2 * ψ|
        ≤ N * (σ ^ 2 * (2 * |σ * logD f (x 0)| + 3 * (K1 * σ ^ 2) + E)) :=
          mul_le_mul_of_nonneg_left vp hN0.le
      _ ≤ N * (σ ^ 2 * J) := by gcongr
      _ = (N * σ ^ 2) * J := by ring
      _ ≤ 2 * l ^ 2 * J := mul_le_mul_of_nonneg_right hNσle hJ0
  have hψ := psi_mem mu v
  have h3 : N * stepMean f (m + 1) l x ^ 2 ≤ C ^ 2 / m := by
    have hC0 : 0 ≤ C / N := (abs_nonneg _).trans hsm
    have : stepMean f (m + 1) l x ^ 2 ≤ (C / N) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsm 2
    calc N * stepMean f (m + 1) l x ^ 2 ≤ N * (C / N) ^ 2 := mul_le_mul_of_nonneg_left this hN0.le
      _ = C ^ 2 / N := by field_simp
      _ ≤ C ^ 2 / m := by
          apply div_le_div_of_nonneg_left (sq_nonneg C) (by linarith)
          simp only [N]; push_cast; linarith
  have h3' : 0 ≤ N * stepMean f (m + 1) l x ^ 2 := by positivity
  have e1 : N * stepVar f (m + 1) l x - 2 * l ^ 2 * Φ0 =
      (N * stepSq f (m + 1) l x - N * (σ ^ 2 * ψ)) + (N * σ ^ 2 - l ^ 2) * ψ +
        l ^ 2 * (ψ - 2 * Φ0) - N * stepMean f (m + 1) l x ^ 2 := by
    unfold stepVar; ring
  rw [e1, hNσ, add_sub_cancel_left]
  have hmu' : mu = -(l ^ 2 * Sn f (m + 1) x) / 2 := hmueq
  have hv' : v = l ^ 2 * Rn f (m + 1) x := hveq
  have a2 : |l ^ 2 / m * ψ| ≤ l ^ 2 / m := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hψ.1]
    exact (mul_le_mul_of_nonneg_left hψ.2 (by positivity)).trans_eq (mul_one _)
  have a3 : |l ^ 2 * (ψ - 2 * Φ0)| = l ^ 2 * |ψ - 2 * Φ0| := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
  have t1 := abs_add_le ((N * stepSq f (m + 1) l x - N * (σ ^ 2 * ψ)) + l ^ 2 / m * ψ)
    (l ^ 2 * (ψ - 2 * Φ0))
  have t2 := abs_add_le (N * stepSq f (m + 1) l x - N * (σ ^ 2 * ψ)) (l ^ 2 / m * ψ)
  have t3 := abs_sub ((N * stepSq f (m + 1) l x - N * (σ ^ 2 * ψ)) + l ^ 2 / m * ψ +
    l ^ 2 * (ψ - 2 * Φ0)) (N * stepMean f (m + 1) l x ^ 2)
  rw [abs_of_nonneg h3'] at t3
  rw [← hmu', ← hv', ← hψd]
  linarith

end Roberts1997.RWM.B3


namespace Roberts1997.RWM.B3

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {f : ℝ → ℝ}

lemma Afrac {A e : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e) : A * (e / (A + 1)) ≤ e :=
  frac_le hA (by linarith) (by linarith) he

lemma logD_bound_r (K r : ℝ) (hK0 : 0 ≤ K) (hKl : ∀ y z, |logD f y - logD f z| ≤ K * |y - z|)
    (y : ℝ) (hy : |y| ≤ |r|) : |logD f y| ≤ |logD f 0| + K * |r| := by
  have := hKl y 0
  have h1 : |logD f y| ≤ |logD f 0| + |logD f y - logD f 0| := by
    have := abs_add_le (logD f 0) (logD f y - logD f 0); simpa using this
  have h2 : K * |y - 0| ≤ K * |r| := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left hy hK0
  linarith

lemma speed_eq (l y : ℝ) : speed f l / 2 * (deriv f y / f y) =
    l ^ 2 * Phi (-(l * Real.sqrt (fisherI f)) / 2) * logD f y := by
  unfold speed speedI logD; ring

theorem drift_L1' (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) (r : ℝ) :
    Tendsto (fun N : ℕ => ∫ x in {x : Fin N → ℝ | |first x| < r},
      |(N : ℝ) * stepMean f N l x - speed f l / 2 * (deriv f (first x) / f (first x))|
        ∂(target f N)) atTop (𝓝 0) := by
  obtain ⟨K1, hK10, hK1⟩ := taylor1 hf
  obtain ⟨K, hK0, hKl, hK⟩ := logD_lip hf
  obtain ⟨C, hC⟩ := stepMean_bound' hf l hl r
  have hI := fisherI_pos hf
  set I := fisherI f with hIdef
  set Φ0 := Phi (-(l * Real.sqrt I) / 2) with hΦ0d
  have hΦ0 := Phi_mem (-(l * Real.sqrt I) / 2)
  set Cr := |logD f 0| + K * |r| with hCrd
  have hCr0 : 0 ≤ Cr := by positivity
  refine L1_tendsto hf l
    (fun N x => (N : ℝ) * stepMean f N l x - speed f l / 2 * (deriv f (first x) / f (first x)))
    (fun N => ?_) r (|C| + l ^ 2 * Cr) (by positivity) ?_ ?_
  · refine (measurable_const.mul (stepMean_meas hf N l)).sub (measurable_const.mul ?_)
    exact (logD_continuous hf).measurable.comp (first_measurable N)
  · intro N hN x hx
    simp only [speed_eq]
    have hc := logD_bound_r K r hK0 hKl (first x) (hx.le.trans (le_abs_self r))
    have h1 := hC N hN x hx.le
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h2 : |(N : ℝ) * stepMean f N l x| ≤ C := by
      rw [abs_mul, abs_of_pos hN0]
      calc (N : ℝ) * |stepMean f N l x| ≤ N * (C / N) := mul_le_mul_of_nonneg_left h1 hN0.le
        _ = C := by field_simp
    have h3 : |l ^ 2 * Φ0 * logD f (first x)| ≤ l ^ 2 * Cr := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg l), abs_of_nonneg hΦ0.1]
      calc l ^ 2 * Φ0 * |logD f (first x)| ≤ l ^ 2 * 1 * Cr := by gcongr; exact hΦ0.2
        _ = l ^ 2 * Cr := by ring
    have := abs_sub (N * stepMean f N l x) (l ^ 2 * Φ0 * logD f (first x))
    have := le_abs_self C
    linarith
  · intro ε hε
    set A := 2 * l ^ 2 * Cr with hAd
    have hA0 : 0 ≤ A := by positivity
    obtain ⟨η1, hη1, hcont⟩ := cont_RS hf l hl ((ε / 12) / (Cr * l ^ 2 + 1)) (by positivity)
    set sv0 := Real.sqrt (l ^ 2 * I / 2) with hsv0d
    have hsv0 : 0 < sv0 := Real.sqrt_pos.2 (by positivity)
    set δ := sv0 * ((ε / 12) / (A + 1)) with hδd
    have hδ : 0 < δ := by positivity
    set τ := min ((ε / 6) / (A + 1)) (δ * ((ε / 6) / (A + 1))) with hτd
    have hτ : 0 < τ := lt_min (by positivity) (by positivity)
    set η := min (I / 2) (min η1 (τ / 3)) with hηd
    have hη : 0 < η := lt_min (by positivity) (lt_min hη1 (by positivity))
    set S := l * Cr + l ^ 2 * K + 4 * K1 * l ^ 3 + Cr * l ^ 2 + 1 with hSd
    have hS : 0 < S := by positivity
    set M := min (τ / 3) (ε / 6) with hMd
    have hM : 0 ≤ M := le_min (by positivity) (by positivity)
    obtain ⟨m0, hm0, hρ⟩ := inv_sqrt_small (M / S) (div_pos (lt_min (by positivity) (by positivity)) hS)
    refine ⟨η, hη, m0 + 1, fun N hN x hx hR hS' hE => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have hm : m0 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    obtain ⟨hu, hu'⟩ := hρ m hm
    have hX : ∀ X : ℝ, 0 ≤ X → X ≤ S → X * (1 / Real.sqrt m) ≤ M := fun X hX0 hXS =>
      (mul_le_mul_of_nonneg_left hu hX0).trans (frac_le hX0 hXS hS hM)
    simp only [speed_eq, first_eq_zero]
    have hc := logD_bound_r K r hK0 hKl (x 0)
      (by rw [first_eq_zero] at hx; exact hx.le.trans (le_abs_self r))
    have hηI : η ≤ I / 2 := min_le_left _ _
    have hη1' : η ≤ η1 := (min_le_right _ _).trans (min_le_left _ _)
    have hητ : η ≤ τ / 3 := (min_le_right _ _).trans (min_le_right _ _)
    have key := drift_pt2 hf hl hK10 hK1 hK0 hK hCr0 hm1 x hc hηI hR hE δ hδ
    obtain ⟨c1, c2⟩ := hcont _ _ (hR.trans hη1') (hS'.trans hη1')
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < m by omega))
    have hM1 : M ≤ τ / 3 := min_le_left _ _
    have hM2 : M ≤ ε / 6 := min_le_right _ _

    have n1 : 0 ≤ l * Cr := by positivity
    have n2 : 0 ≤ l ^ 2 * K := by positivity
    have n3 : 0 ≤ 4 * K1 * l ^ 3 := by positivity
    have n4 : 0 ≤ Cr * l ^ 2 := by positivity
    have p1 : 4 * K1 * l ^ 2 * (l / Real.sqrt m) ≤ ε / 6 := by
      have := hX (4 * K1 * l ^ 3) n3 (by rw [hSd]; linarith)
      have e : 4 * K1 * l ^ 2 * (l / Real.sqrt m) = 4 * K1 * l ^ 3 * (1 / Real.sqrt m) := by
        field_simp
      linarith
    have pt1 : l / Real.sqrt m * Cr ≤ τ / 3 := by
      have := hX (l * Cr) n1 (by rw [hSd]; linarith)
      have e : l / Real.sqrt m * Cr = l * Cr * (1 / Real.sqrt m) := by field_simp
      linarith
    have pt2 : l ^ 2 * K / Real.sqrt m ≤ τ / 3 := by
      have := hX (l ^ 2 * K) n2 (by rw [hSd]; linarith)
      have e : l ^ 2 * K / Real.sqrt m = l ^ 2 * K * (1 / Real.sqrt m) := by field_simp
      linarith
    have p3 : Cr * (l ^ 2 / m) ≤ ε / 6 := by
      have := hX (Cr * l ^ 2) n4 (by rw [hSd]; linarith)
      have e : Cr * (l ^ 2 / m) = Cr * l ^ 2 * (1 / (m : ℝ)) := by field_simp
      have := mul_le_mul_of_nonneg_left hu' n4
      linarith
    have p4 : Cr * l ^ 2 * (|psi (-(l ^ 2 * Sn f (m + 1) x) / 2) (l ^ 2 * Rn f (m + 1) x) -
            2 * Φ0| + |Phi ((-(l ^ 2 * Sn f (m + 1) x) / 2) / Real.sqrt (l ^ 2 * Rn f (m + 1) x)) -
            Φ0|) ≤ ε / 6 := by
      have h := Afrac (show 0 ≤ Cr * l ^ 2 by positivity) (show 0 ≤ ε / 12 by positivity)
      have := mul_le_mul_of_nonneg_left (add_le_add c1 c2) (show 0 ≤ Cr * l ^ 2 by positivity)
      linarith
    set t := l / Real.sqrt m * Cr + (η + l ^ 2 * K / Real.sqrt m) with htd
    have htτ : t ≤ τ := by linarith
    have ht0 : 0 ≤ t := by positivity
    have pA : A * (t + 2 * δ / sv0 + t / δ) ≤ ε / 6 + ε / 6 + ε / 6 := by
      have a1 : A * τ ≤ ε / 6 :=
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hA0).trans (Afrac hA0 (by positivity))
      have a2 : A * (2 * δ / sv0) ≤ ε / 6 := by
        have : 2 * δ / sv0 = (ε / 6) / (A + 1) := by rw [hδd]; field_simp; ring
        rw [this]; exact Afrac hA0 (by positivity)
      have a3 : A * (τ / δ) ≤ ε / 6 := by
        have : τ / δ ≤ (ε / 6) / (A + 1) := by
          rw [div_le_iff₀ hδ, mul_comm]; exact min_le_right _ _
        exact (mul_le_mul_of_nonneg_left this hA0).trans (Afrac hA0 (by positivity))
      have b1 : A * t ≤ A * τ := mul_le_mul_of_nonneg_left htτ hA0
      have b2 : A * (t / δ) ≤ A * (τ / δ) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htτ hδ.le) hA0
      have : A * (t + 2 * δ / sv0 + t / δ) = A * t + A * (2 * δ / sv0) + A * (t / δ) := by ring
      linarith
    have : 2 * l ^ 2 * Cr * (t + 2 * δ / Real.sqrt (l ^ 2 * I / 2) + t / δ) =
        A * (t + 2 * δ / sv0 + t / δ) := rfl
    linarith

theorem var_L1' (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) (r : ℝ) :
    Tendsto (fun N : ℕ => ∫ x in {x : Fin N → ℝ | |first x| < r},
      |(N : ℝ) * stepVar f N l x - speed f l| ∂(target f N)) atTop (𝓝 0) := by
  obtain ⟨K1, hK10, hK1⟩ := taylor1 hf
  obtain ⟨K, hK0, hKl, hK⟩ := logD_lip hf
  obtain ⟨C, hC⟩ := stepMean_bound' hf l hl r
  have hI := fisherI_pos hf
  set I := fisherI f with hIdef
  set Φ0 := Phi (-(l * Real.sqrt I) / 2) with hΦ0d
  have hΦ0 := Phi_mem (-(l * Real.sqrt I) / 2)
  set Cr := |logD f 0| + K * |r| with hCrd
  have hCr0 : 0 ≤ Cr := by positivity
  have hsp : speed f l = 2 * l ^ 2 * Φ0 := rfl
  refine L1_tendsto hf l (fun N x => (N : ℝ) * stepVar f N l x - speed f l)
    (fun N => (measurable_const.mul (stepVar_meas hf N l)).sub measurable_const) r
    (4 * l ^ 2) (by positivity) ?_ ?_
  · intro N hN x _
    obtain ⟨h0, h1⟩ := stepVar_bounds' hf l N hN x
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hb : (N : ℝ) * sigmaSq N l ≤ 2 * l ^ 2 := by
      unfold sigmaSq
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg l]
    have hv : (N : ℝ) * stepVar f N l x ≤ 2 * l ^ 2 :=
      (mul_le_mul_of_nonneg_left h1 hN0.le).trans hb
    have hv0 : 0 ≤ (N : ℝ) * stepVar f N l x := mul_nonneg hN0.le h0
    have hs0 : 0 ≤ speed f l := by rw [hsp]; have := hΦ0.1; positivity
    have hs1 : speed f l ≤ 2 * l ^ 2 := by
      rw [hsp]; have := mul_le_mul_of_nonneg_left hΦ0.2 (show 0 ≤ 2 * l ^ 2 by positivity)
      linarith
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg l]
  · intro ε hε
    obtain ⟨η1, hη1, hcont⟩ := cont_RS hf l hl ((ε / 4) / (l ^ 2 + 1)) (by positivity)
    set η := min (I / 2) (min η1 ((ε / 4) / (2 * l ^ 2 + 1))) with hηd
    have hη : 0 < η := lt_min (by positivity) (lt_min hη1 (by positivity))
    set S := 4 * l ^ 3 * Cr + 2 * l ^ 4 * K + 6 * K1 * l ^ 4 + l ^ 2 + C ^ 2 + 1 with hSd
    have hS : 0 < S := by positivity
    obtain ⟨m0, hm0, hρ⟩ := inv_sqrt_small ((ε / 2) / S) (by positivity)
    refine ⟨η, hη, m0 + 1, fun N hN x hx hR hS' hE => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have hm : m0 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    obtain ⟨hu, hu'⟩ := hρ m hm
    have hc := logD_bound_r K r hK0 hKl (x 0)
      (by rw [first_eq_zero] at hx; exact hx.le.trans (le_abs_self r))
    have hsmb := hC (m + 1) (by omega) x hx.le
    have hηI : η ≤ I / 2 := min_le_left _ _
    have hη1' : η ≤ η1 := (min_le_right _ _).trans (min_le_left _ _)
    have hη2 : η ≤ (ε / 4) / (2 * l ^ 2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have key := var_pt2 hf hl hK10 hK1 hK0 hK hCr0 hm1 x hc hsmb hηI hR hE
    obtain ⟨c1, _⟩ := hcont _ _ (hR.trans hη1') (hS'.trans hη1')
    rw [hsp]
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < m by omega))
    set u := 1 / Real.sqrt m with hud
    set w := 1 / (m : ℝ) with hwd
    have hu0 : 0 ≤ u := by positivity
    have e1 : 2 * l ^ 2 * (2 * ((l / Real.sqrt m) * Cr) + 3 * (K1 * (l ^ 2 / m)) +
          (η + l ^ 2 * K / Real.sqrt m)) + l ^ 2 / m + C ^ 2 / m =
        (4 * l ^ 3 * Cr + 2 * l ^ 4 * K) * u + (6 * K1 * l ^ 4 + l ^ 2 + C ^ 2) * w +
          2 * l ^ 2 * η := by
      rw [hud, hwd]; field_simp; ring
    have q1 : (6 * K1 * l ^ 4 + l ^ 2 + C ^ 2) * w ≤ (6 * K1 * l ^ 4 + l ^ 2 + C ^ 2) * u :=
      mul_le_mul_of_nonneg_left hu' (by positivity)
    have q2 : (4 * l ^ 3 * Cr + 2 * l ^ 4 * K + (6 * K1 * l ^ 4 + l ^ 2 + C ^ 2)) * u ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hu (by positivity)).trans
        (frac_le (by positivity) (by rw [hSd]; linarith) hS (by positivity))
    have q3 : 2 * l ^ 2 * η ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left hη2 (by positivity)).trans (Afrac (by positivity) (by positivity))
    have q4 : l ^ 2 * |psi (-(l ^ 2 * Sn f (m + 1) x) / 2) (l ^ 2 * Rn f (m + 1) x) - 2 * Φ0| ≤
        ε / 4 :=
      (mul_le_mul_of_nonneg_left c1 (by positivity)).trans (Afrac (by positivity) (by positivity))
    have : (4 * l ^ 3 * Cr + 2 * l ^ 4 * K + (6 * K1 * l ^ 4 + l ^ 2 + C ^ 2)) * u =
      (4 * l ^ 3 * Cr + 2 * l ^ 4 * K) * u + (6 * K1 * l ^ 4 + l ^ 2 + C ^ 2) * u := by ring
    have hmul : 2 * l ^ 2 * Φ0 = 2 * l ^ 2 * Phi (-(l * Real.sqrt (fisherI f)) / 2) := rfl
    linarith

end Roberts1997.RWM.B3



open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Roberts1997.RWM

variable {f : ℝ → ℝ}

theorem stepMean_measurable (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) :
    Measurable (stepMean f N l) := B3.stepMean_meas hf N l

theorem stepVar_measurable (hf : IsRegularTarget f) (N : ℕ) (l : ℝ) :
    Measurable (stepVar f N l) := B3.stepVar_meas hf N l

theorem stepMean_bound (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) (r : ℝ) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → ℝ, |first x| ≤ r →
      |stepMean f N l x| ≤ C / N := B3.stepMean_bound' hf l hl r

theorem stepVar_bounds (hf : IsRegularTarget f) (l : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (x : Fin N → ℝ) : 0 ≤ stepVar f N l x ∧ stepVar f N l x ≤ sigmaSq N l :=
  B3.stepVar_bounds' hf l N hN x

theorem drift_L1 (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) (r : ℝ) :
    Tendsto (fun N : ℕ => ∫ x in {x : Fin N → ℝ | |first x| < r},
      |(N : ℝ) * stepMean f N l x - speed f l / 2 * (deriv f (first x) / f (first x))|
        ∂(target f N)) atTop (𝓝 0) := B3.drift_L1' hf l hl r

theorem var_L1 (hf : IsRegularTarget f) (l : ℝ) (hl : 0 < l) (r : ℝ) :
    Tendsto (fun N : ℕ => ∫ x in {x : Fin N → ℝ | |first x| < r},
      |(N : ℝ) * stepVar f N l x - speed f l| ∂(target f N)) atTop (𝓝 0) :=
  B3.var_L1' hf l hl r

end Roberts1997.RWM


