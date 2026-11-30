-- Prove2me | Definitions.hex_04.hex_25.Def_AutobidSPPE_Lib_ConstES
-- name    : AutobidSPPE_Lib_ConstES
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T06:40:25.189426+00:00
-- url     : https://prove2.me/theorems/04254423-7ade-58f2-b77f-4b57b5acf446
-- title:
--   Autobidding SPPE library: constants and endpoint spending bounds
-- statement:
--   Supporting library for the analysis of second-price pacing with independent uniform values (Chen–Morgenstern–Yang, §2.3 and §2.5).
--
--   **Constants.** For the certified support bounds $\hat v$ and budgets $\rho>0$, it records the elementary facts about the constants of (10)–(16): $U=\max_i\hat v_i>0$, $\rho_{\min}>0$, $0<\varrho\le\min\{1/4,\rho_{\min}/(2U)\}$, $0<\gamma\le\varrho\le 1$, $\gamma\,m!\le\varrho^{2m}$ for $m\le n$, $L_r\ge\max\{1,U^2/\rho_i^2\}$, $L_p\gamma=2$, $b_0=1+L_rL_p>1$, $C_{\mathrm{tri}},D_{\mathrm{tri}}\ge1$, $W\ge\max\{2,4D_{\mathrm{tri}}/\gamma\}$, $0<\varepsilon\le\min\{1/2,\gamma/(4L_p(b_0+D_{\mathrm{tri}}))\}$, $0<\delta<1$ with $\delta W=\varepsilon$; under the step condition (13), $0<\tau_i\le 1/b_0$, $\tau_j\le\delta^{j-i}\tau_i$ for $i\le j$, $\tau_{\min}>0$, and $\theta=1-\gamma\tau_{\min}/2\in(0,1)$ with $1-\tau_i\le\theta$.
--
--   **Endpoint spending.** For an endpoint profile $y\ge0$ and $Z_i=\max_{j\ne i}y_jU_j$ with i.i.d. unit uniforms $U_j$, the spending $s_i(y)=\mathbb E[Z_i(1-Z_i/y_i)_+]$ satisfies
--
--   1. $0\le s_i(y)\le y_i/4$;
--   2. $|s_i(y)-s_i(y')|\le\|y-y'\|_\infty$ when $y_i=y'_i$ (1-Lipschitz in the rivals);
--   3. $0\le s_i(a',y_{-i})-s_i(a,y_{-i})\le a'-a$ for $0\le a\le a'$;
--   4. $(a'-a)\,s_i(a,y_{-i})^2\le a a'\,\big(s_i(a',y_{-i})-s_i(a,y_{-i})\big)$ for $0<a\le a'$;
--   5. $s_i(y)>0$ when all endpoints are positive and $n\ge2$.
--
--   These are the facts behind Lemmas 2.7 and 2.12 of the paper.
-- source:
--   Chen–Morgenstern–Yang, Convergent Dynamics in Second Price Autobidding Games, STOC 2027 submission #758, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/758.pdf, §2 (pp. 7–24)

import Mathlib
import Definitions.hex_95.hex_5d.Def_AutobidSPPE_StepCondition
import Definitions.hex_cb.hex_36.Def_AutobidSPPE_theta
import Definitions.hex_7b.hex_ac.Def_AutobidSPPE_T0
import Definitions.hex_03.hex_c8.Def_AutobidSPPE_Perr
import Definitions.hex_9c.hex_e1.Def_AutobidSPPE_Qres
import Definitions.hex_96.hex_1c.Def_AutobidSPPE_Cres
import Definitions.hex_9c.hex_60.Def_AutobidSPPE_endpointSpend
section
namespace AutobidSPPE
theorem supU_spec {n : ℕ} (hn : 1 ≤ n) (vhat : Fin n → ℝ) (h : ∀ i, 0 < vhat i) :
    0 < supU vhat ∧ ∀ i, vhat i ≤ supU vhat := by
  have hle : ∀ i, vhat i ≤ supU vhat := fun i => le_ciSup (Set.finite_range _).bddAbove i
  exact ⟨lt_of_lt_of_le (h ⟨0, by omega⟩) (hle _), hle⟩
theorem rhoMin_spec {n : ℕ} (hn : 1 ≤ n) (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i) :
    0 < rhoMin ρ ∧ ∀ i, rhoMin ρ ≤ ρ i := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, fun i => ciInf_le (Set.finite_range _).bddBelow i⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := ρ)
  unfold rhoMin; rw [← hi]; exact hρ i
theorem varrho_spec {n : ℕ} (hn : 1 ≤ n) (vhat ρ : Fin n → ℝ) (hv : ∀ i, 0 < vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    0 < varrho vhat ρ ∧ varrho vhat ρ ≤ 1 / 4 ∧ varrho vhat ρ ≤ rhoMin ρ / (2 * supU vhat) := by
  have h1 := (supU_spec hn vhat hv).1
  have h2 := (rhoMin_spec hn ρ hρ).1
  refine ⟨?_, min_le_left _ _, min_le_right _ _⟩
  unfold varrho
  exact lt_min (by norm_num) (by positivity)
theorem gammaLow_spec {n : ℕ} (hn : 1 ≤ n) (vhat ρ : Fin n → ℝ) (hv : ∀ i, 0 < vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    0 < gammaLow vhat ρ ∧ gammaLow vhat ρ ≤ varrho vhat ρ ∧ gammaLow vhat ρ ≤ 1 ∧
    (∀ m : ℕ, m ≤ n → gammaLow vhat ρ * (m.factorial : ℝ) ≤ varrho vhat ρ ^ (2 * m)) ∧
    (∀ m : ℕ, m + 1 ≤ n → gammaLow vhat ρ * (m.factorial : ℝ) ≤ varrho vhat ρ ^ (2 * (m + 1))) := by
  obtain ⟨hp, hq, -⟩ := varrho_spec hn vhat ρ hv hρ
  set r := varrho vhat ρ with hr
  have hr1 : r ≤ 1 := by linarith
  have hnf : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hg : gammaLow vhat ρ = r ^ (2 * n) / (n.factorial : ℝ) := rfl
  have hgle : gammaLow vhat ρ ≤ r ^ (2 * n) := by
    rw [hg]; exact div_le_self (by positivity) hnf
  have key : ∀ m : ℕ, m ≤ n → gammaLow vhat ρ * (m.factorial : ℝ) ≤ r ^ (2 * n) := by
    intro m hm
    rw [hg, div_mul_eq_mul_div, div_le_iff₀ hfpos]
    have : (m.factorial : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hm
    exact mul_le_mul_of_nonneg_left this (by positivity)
  refine ⟨by rw [hg]; positivity, ?_, ?_, ?_, ?_⟩
  · calc gammaLow vhat ρ ≤ r ^ (2 * n) := hgle
      _ ≤ r ^ 1 := pow_le_pow_of_le_one hp.le hr1 (by omega)
      _ = r := pow_one r
  · calc gammaLow vhat ρ ≤ r ^ (2 * n) := hgle
      _ ≤ 1 := pow_le_one₀ hp.le hr1
  · intro m hm
    calc gammaLow vhat ρ * (m.factorial : ℝ) ≤ r ^ (2 * n) := key m hm
      _ ≤ r ^ (2 * m) := pow_le_pow_of_le_one hp.le hr1 (by omega)
  · intro m hm
    calc gammaLow vhat ρ * (m.factorial : ℝ) ≤ r ^ (2 * n) := key m (by omega)
      _ ≤ r ^ (2 * (m + 1)) := pow_le_pow_of_le_one hp.le hr1 (by omega)
theorem Lr_spec {n : ℕ} (hn : 1 ≤ n) (vhat ρ : Fin n → ℝ) (hv : ∀ i, 0 < vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    1 ≤ Lr vhat ρ ∧ ∀ i, supU vhat ^ 2 / ρ i ^ 2 ≤ Lr vhat ρ := by
  obtain ⟨h2, h2'⟩ := rhoMin_spec hn ρ hρ
  refine ⟨le_max_left _ _, fun i => ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ h2.le (h2' i) 2
theorem Lp_spec {n : ℕ} (hn : 1 ≤ n) (vhat ρ : Fin n → ℝ) (hv : ∀ i, 0 < vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    2 ≤ Lp vhat ρ ∧ Lp vhat ρ * gammaLow vhat ρ = 2 := by
  obtain ⟨hg, -, hg1, -⟩ := gammaLow_spec hn vhat ρ hv hρ
  unfold Lp
  refine ⟨?_, div_mul_cancel₀ _ hg.ne'⟩
  rw [le_div_iff₀ hg]; nlinarith
theorem b0_spec {n : ℕ} (hn : 1 ≤ n) (vhat ρ : Fin n → ℝ) (hv : ∀ i, 0 < vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    1 < b0 vhat ρ ∧ b0 vhat ρ = 1 + Lr vhat ρ * Lp vhat ρ := by
  have h1 := (Lr_spec hn vhat ρ hv hρ).1
  have h2 := (Lp_spec hn vhat ρ hv hρ).1
  refine ⟨?_, rfl⟩
  unfold b0; nlinarith
theorem Ctri_spec {n : ℕ} (hn : 1 ≤ n) (vhat ρ : Fin n → ℝ) (hv : ∀ i, 0 < vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    1 ≤ Ctri vhat ρ ∧ 1 ≤ Dtri vhat ρ ∧ Dtri vhat ρ = Lr vhat ρ * Ctri vhat ρ ∧
    Ctri vhat ρ = (1 + Lp vhat ρ) ^ n := by
  have h1 := (Lr_spec hn vhat ρ hv hρ).1
  have h2 := (Lp_spec hn vhat ρ hv hρ).1
  have hC : 1 ≤ Ctri vhat ρ := by
    unfold Ctri; exact one_le_pow₀ (by linarith)
  refine ⟨hC, ?_, rfl, rfl⟩
  unfold Dtri; nlinarith
theorem W_spec {n : ℕ} (hn : 1 ≤ n) (vhat ρ : Fin n → ℝ) (hv : ∀ i, 0 < vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    2 ≤ W vhat ρ ∧ 4 * Dtri vhat ρ / gammaLow vhat ρ ≤ W vhat ρ :=
  ⟨le_max_left _ _, le_max_right _ _⟩
theorem eps_spec {n : ℕ} (hn : 1 ≤ n) (vhat ρ : Fin n → ℝ) (hv : ∀ i, 0 < vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    0 < eps vhat ρ ∧ eps vhat ρ ≤ 1 / 2 ∧
    eps vhat ρ ≤ gammaLow vhat ρ / (4 * Lp vhat ρ * (b0 vhat ρ + Dtri vhat ρ)) := by
  have hg := (gammaLow_spec hn vhat ρ hv hρ).1
  have h2 := (Lp_spec hn vhat ρ hv hρ).1
  have h3 := (b0_spec hn vhat ρ hv hρ).1
  have h4 := (Ctri_spec hn vhat ρ hv hρ).2.1
  refine ⟨?_, min_le_left _ _, min_le_right _ _⟩
  unfold eps
  exact lt_min (by norm_num) (by apply div_pos hg; apply mul_pos (by linarith); linarith)
theorem delta_spec {n : ℕ} (hn : 1 ≤ n) (vhat ρ : Fin n → ℝ) (hv : ∀ i, 0 < vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    0 < delta vhat ρ ∧ delta vhat ρ < 1 ∧ delta vhat ρ * W vhat ρ = eps vhat ρ := by
  obtain ⟨he, he2, -⟩ := eps_spec hn vhat ρ hv hρ
  have hW := (W_spec hn vhat ρ hv hρ).1
  unfold delta
  refine ⟨div_pos he (by linarith), ?_, div_mul_cancel₀ _ (by linarith)⟩
  rw [div_lt_one (by linarith)]; linarith
theorem step_spec {n : ℕ} (hn : 1 ≤ n) (vhat ρ τ : Fin n → ℝ) (hv : ∀ i, 0 < vhat i)
    (hρ : ∀ i, 0 < ρ i) (hτ : StepCondition vhat ρ τ) :
    (∀ i, 0 < τ i ∧ τ i ≤ 1 / b0 vhat ρ ∧ τ i < 1) ∧
    (∀ i j : Fin n, i ≤ j → τ j ≤ delta vhat ρ ^ (j.val - i.val) * τ i) ∧
    0 < tauMin τ ∧ (∀ i, tauMin τ ≤ τ i) := by
  obtain ⟨hd0, hd1, -⟩ := delta_spec hn vhat ρ hv hρ
  have hb := (b0_spec hn vhat ρ hv hρ).1
  have hpos : ∀ i, 0 < τ i := fun i => (hτ i).1
  have chain : ∀ d : ℕ, ∀ i j : Fin n, j.val = i.val + d →
      τ j ≤ delta vhat ρ ^ d * τ i := by
    intro d
    induction d with
    | zero =>
      intro i j h
      have : j = i := Fin.ext (by omega)
      subst this; simp
    | succ d ih =>
      intro i j h
      have hj : 0 < j.val := by omega
      let j' : Fin n := ⟨j.val - 1, by omega⟩
      have h1 : τ j ≤ delta vhat ρ * τ j' := (hτ j).2.2 j' (by simp [j']; omega)
      have h2 : τ j' ≤ delta vhat ρ ^ d * τ i := ih i j' (by simp [j']; omega)
      calc τ j ≤ delta vhat ρ * τ j' := h1
        _ ≤ delta vhat ρ * (delta vhat ρ ^ d * τ i) := mul_le_mul_of_nonneg_left h2 hd0.le
        _ = delta vhat ρ ^ (d + 1) * τ i := by ring
  have hchain : ∀ i j : Fin n, i ≤ j → τ j ≤ delta vhat ρ ^ (j.val - i.val) * τ i := by
    intro i j hij
    exact chain _ i j (by have : i.val ≤ j.val := hij; omega)
  have h0 : τ ⟨0, by omega⟩ ≤ 1 / b0 vhat ρ := (hτ ⟨0, by omega⟩).2.1 rfl
  have hb1 : 1 / b0 vhat ρ < 1 := by rw [div_lt_one (by linarith)]; exact hb
  have hall : ∀ i, τ i ≤ 1 / b0 vhat ρ := by
    intro i
    have := hchain ⟨0, by omega⟩ i (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hp : delta vhat ρ ^ (i.val - 0) ≤ 1 := pow_le_one₀ hd0.le hd1.le
    calc τ i ≤ delta vhat ρ ^ (i.val - 0) * τ ⟨0, by omega⟩ := this
      _ ≤ 1 * τ ⟨0, by omega⟩ := mul_le_mul_of_nonneg_right hp (hpos _).le
      _ ≤ 1 / b0 vhat ρ := by linarith
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun i => ⟨hpos i, hall i, lt_of_le_of_lt (hall i) hb1⟩, hchain, ?_,
    fun i => ciInf_le (Set.finite_range _).bddBelow i⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := τ)
  unfold tauMin; rw [← hi]; exact hpos i
theorem theta_spec {n : ℕ} (hn : 1 ≤ n) (vhat ρ τ : Fin n → ℝ) (hv : ∀ i, 0 < vhat i)
    (hρ : ∀ i, 0 < ρ i) (hτ : StepCondition vhat ρ τ) :
    0 < theta vhat ρ τ ∧ theta vhat ρ τ < 1 ∧
    (∀ i, 1 - gammaLow vhat ρ * τ i / 2 ≤ theta vhat ρ τ) ∧
    (∀ i, 0 ≤ 1 - τ i ∧ 1 - τ i ≤ theta vhat ρ τ) := by
  obtain ⟨hs, -, hm, hml⟩ := step_spec hn vhat ρ τ hv hρ hτ
  obtain ⟨hg, -, hg1, -⟩ := gammaLow_spec hn vhat ρ hv hρ
  have i0 : Fin n := ⟨0, by omega⟩
  have ht1 : tauMin τ < 1 := lt_of_le_of_lt (hml i0) (hs i0).2.2
  unfold theta
  refine ⟨?_, ?_, fun i => ?_, fun i => ⟨by linarith [(hs i).2.2], ?_⟩⟩
  · nlinarith
  · nlinarith
  · have := hml i; nlinarith
  · have := hml i; have := (hs i).1; nlinarith
end AutobidSPPE
end

section
namespace AutobidSPPE.FES
open MeasureTheory ProbabilityTheory
noncomputable def g (a t : ℝ) : ℝ := t * max (1 - t / a) 0
lemma g_eq (a t : ℝ) (ha : 0 < a) : g a t = t * max (a - t) 0 / a := by
  unfold g
  rw [mul_div_assoc, ← max_div_div_right ha.le, zero_div, sub_div, div_self ha.ne']
lemma g_nonneg (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) : 0 ≤ g a t := by
  rw [g_eq a t ha]; positivity
lemma g_le (a t : ℝ) (ha : 0 < a) (_ht : 0 ≤ t) : g a t ≤ a / 4 := by
  rw [g_eq a t ha, div_le_div_iff₀ ha (by norm_num)]
  rcases le_total (a - t) 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith [sq_nonneg (a - 2 * t)]
lemma g_lip (a t t' : ℝ) (ha : 0 < a) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    |g a t - g a t'| ≤ |t - t'| := by
  rw [g_eq a t ha, g_eq a t' ha, ← sub_div, abs_div, abs_of_pos ha, div_le_iff₀ ha]
  rcases le_total (a - t) 0 with h | h <;> rcases le_total (a - t') 0 with h' | h'
  · simp [max_eq_right h, max_eq_right h']; positivity
  · rw [max_eq_right h, max_eq_left h', abs_le, abs_of_nonneg (by linarith : (0:ℝ) ≤ t - t')]
    constructor <;> nlinarith
  · rw [max_eq_left h, max_eq_right h', abs_le, abs_of_nonpos (by linarith : t - t' ≤ 0)]
    constructor <;> nlinarith
  · rw [max_eq_left h, max_eq_left h', abs_le]
    rcases le_total t t' with h2 | h2
    · rw [abs_of_nonpos (by linarith : t - t' ≤ 0)]; constructor <;> nlinarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ t - t')]; constructor <;> nlinarith
lemma g_mono (a a' t : ℝ) (ha : 0 < a) (haa : a ≤ a') (ht : 0 ≤ t) :
    0 ≤ g a' t - g a t ∧ g a' t - g a t ≤ a' - a := by
  have ha' : 0 < a' := lt_of_lt_of_le ha haa
  rw [g_eq a t ha, g_eq a' t ha', div_sub_div _ _ ha'.ne' ha.ne']
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  rcases le_total (a - t) 0 with h | h <;> rcases le_total (a' - t) 0 with h' | h'
  · simp [max_eq_right h, max_eq_right h']; nlinarith [mul_nonneg (sub_nonneg.2 haa) (mul_pos ha' ha).le]
  · rw [max_eq_right h, max_eq_left h']; constructor
    · nlinarith [mul_nonneg ht h']
    · nlinarith [mul_nonneg ha.le (sq_nonneg (a'-t)), mul_nonneg ha.le (mul_nonneg ha'.le (sub_nonneg.2 (by linarith : a ≤ t)))]
  · have e1 : t = a := by linarith
    have e2 : a' = a := by linarith
    subst e1; subst e2; simp
  · rw [max_eq_left h, max_eq_left h']
    have e : t * (a' - t) * a - a' * (t * (a - t)) = t ^ 2 * (a' - a) := by ring
    rw [e]
    have hta : t ^ 2 ≤ a * a' := by nlinarith
    constructor
    · nlinarith [sq_nonneg t]
    · nlinarith [mul_le_mul_of_nonneg_left hta (sub_nonneg.2 haa)]
lemma g_lower (a a' t : ℝ) (ha : 0 < a) (haa : a ≤ a') (ht : 0 ≤ t) :
    (a' - a) * g a t ^ 2 ≤ a * a' * (g a' t - g a t) := by
  have ha' : 0 < a' := lt_of_lt_of_le ha haa
  rcases le_total (a - t) 0 with h | h
  · have : g a t = 0 := by rw [g_eq a t ha, max_eq_right h]; simp
    rw [this]; have := (g_mono a a' t ha haa ht).1; simp; nlinarith [mul_pos ha ha']
  · have h' : 0 ≤ a' - t := by linarith
    have hd : g a' t - g a t = t ^ 2 * (a' - a) / (a * a') := by
      rw [g_eq a t ha, g_eq a' t ha', max_eq_left h, max_eq_left h']; field_simp; ring
    have hg : g a t = t * (a - t) / a := by rw [g_eq a t ha, max_eq_left h]
    rw [hd, hg]
    have e : a * a' * (t ^ 2 * (a' - a) / (a * a')) = (a' - a) * t ^ 2 := by field_simp
    rw [e]
    have : (t * (a - t) / a) ^ 2 ≤ t ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have h2 : a - t ≤ a := by linarith
      have : (a - t) ^ 2 ≤ a ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_left this (sub_nonneg.2 haa)
instance condUnitProb : IsProbabilityMeasure (cond (volume : Measure ℝ) (Set.Icc (0:ℝ) 1)) :=
  cond_isProbabilityMeasure_of_finite (by simp) (by simp)
instance valueLawOneProb (n : ℕ) : IsProbabilityMeasure (valueLaw (fun _ : Fin n => (1:ℝ))) := by
  unfold valueLaw; infer_instance
lemma ae_mem (n : ℕ) : ∀ᵐ u ∂(valueLaw (fun _ : Fin n => (1:ℝ))), ∀ j, u j ∈ Set.Icc (0:ℝ) 1 := by
  rw [ae_all_iff]; intro j
  unfold valueLaw
  exact Measure.tendsto_eval_ae_ae.eventually (ae_cond_mem measurableSet_Icc)
lemma hO_update {n : ℕ} (y u : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    highestOther (Function.update y i a) u i = highestOther y u i := by
  unfold highestOther; split_ifs with h
  · apply Finset.sup'_congr h rfl; intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rfl
lemma hO_nonneg {n : ℕ} (y u : Fin n → ℝ) (i : Fin n) (hy : ∀ j, 0 ≤ y j) (hu : ∀ j, 0 ≤ u j) :
    0 ≤ highestOther y u i := by
  unfold highestOther; split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact le_trans (mul_nonneg (hy j) (hu j)) (Finset.le_sup' (fun j => y j * u j) hj)
  · rfl
lemma hO_lip {n : ℕ} (y y' u : Fin n → ℝ) (i : Fin n) (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) 1) :
    |highestOther y u i - highestOther y' u i| ≤ ‖y - y'‖ := by
  have key : ∀ j, |y j * u j - y' j * u j| ≤ ‖y - y'‖ := by
    intro j
    have h1 : |y j * u j - y' j * u j| = |y j - y' j| * u j := by
      rw [← sub_mul, abs_mul, abs_of_nonneg (hu j).1]
    rw [h1]
    have h2 : |y j - y' j| ≤ ‖y - y'‖ := by
      have := norm_le_pi_norm (y - y') j
      simpa [Real.norm_eq_abs] using this
    calc |y j - y' j| * u j ≤ |y j - y' j| * 1 :=
          mul_le_mul_of_nonneg_left (hu j).2 (abs_nonneg _)
      _ ≤ ‖y - y'‖ := by simpa using h2
  unfold highestOther; split_ifs with h
  · rw [abs_le]; constructor
    · have : (Finset.univ.erase i).sup' h (fun j => y' j * u j) ≤
          (Finset.univ.erase i).sup' h (fun j => y j * u j) + ‖y - y'‖ := by
        apply Finset.sup'_le; intro j hj
        have := (abs_le.1 (key j)).1
        have h3 : y j * u j ≤ (Finset.univ.erase i).sup' h (fun j => y j * u j) :=
          Finset.le_sup' (fun j => y j * u j) hj
        linarith
      linarith
    · have : (Finset.univ.erase i).sup' h (fun j => y j * u j) ≤
          (Finset.univ.erase i).sup' h (fun j => y' j * u j) + ‖y - y'‖ := by
        apply Finset.sup'_le; intro j hj
        have := (abs_le.1 (key j)).2
        have h3 : y' j * u j ≤ (Finset.univ.erase i).sup' h (fun j => y' j * u j) :=
          Finset.le_sup' (fun j => y' j * u j) hj
        linarith
      linarith
  · simp
lemma hO_cont {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : Continuous (fun u => highestOther y u i) := by
  unfold highestOther; split_ifs with h
  · exact Continuous.finset_sup'_apply h (fun j _ => continuous_const.mul (continuous_apply j))
  · exact continuous_const
lemma g_cont (a : ℝ) {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    Continuous (fun u => g a (highestOther y u i)) := by
  unfold g
  have hc := hO_cont y i
  exact hc.mul ((continuous_const.sub (hc.div_const a)).max continuous_const)
lemma ES_eq {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (h : 0 < y i) :
    endpointSpend y i = ∫ u, g (y i) (highestOther y u i) ∂(valueLaw (fun _ : Fin n => (1:ℝ))) := by
  unfold endpointSpend; rw [if_pos h]; rfl
lemma integrable_g {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n) (a : ℝ) (ha : 0 < a) :
    Integrable (fun u => g a (highestOther y u i)) (valueLaw (fun _ : Fin n => (1:ℝ))) := by
  refine Integrable.of_bound (g_cont a y i).aestronglyMeasurable (a / 4) ?_
  filter_upwards [ae_mem n] with u hu
  have hz := hO_nonneg y u i hy (fun j => (hu j).1)
  rw [Real.norm_eq_abs, abs_of_nonneg (g_nonneg a _ ha hz)]
  exact g_le a _ ha hz
lemma update_nonneg {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n) (a : ℝ) (ha : 0 ≤ a) :
    ∀ j, 0 ≤ Function.update y i a j := by
  intro j; rcases eq_or_ne j i with h | h
  · subst h; simpa using ha
  · rw [Function.update_of_ne h]; exact hy j
lemma sq_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (hf : AEStronglyMeasurable f μ) (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  have hm : MemLp f 2 μ := MemLp.of_bound hf C hC
  have := variance_eq_sub hm
  have h0 := variance_nonneg f μ
  rw [this] at h0
  have : (fun x => f x ^ 2) = f ^ 2 := by funext x; simp
  rw [this]; linarith
end AutobidSPPE.FES
open MeasureTheory
namespace AutobidSPPE
theorem ES_nonneg_le {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n) :
    0 ≤ endpointSpend y i ∧ endpointSpend y i ≤ y i / 4 := by
  by_cases h : 0 < y i
  · rw [FES.ES_eq y i h]
    have hint := FES.integrable_g y hy i (y i) h
    constructor
    · apply integral_nonneg_of_ae
      filter_upwards [FES.ae_mem n] with u hu
      exact FES.g_nonneg _ _ h (FES.hO_nonneg y u i hy (fun j => (hu j).1))
    · have := integral_mono_ae hint (integrable_const (y i / 4)) (by
        filter_upwards [FES.ae_mem n] with u hu
        exact FES.g_le _ _ h (FES.hO_nonneg y u i hy (fun j => (hu j).1)))
      simpa using this
  · unfold endpointSpend; rw [if_neg h]
    exact ⟨le_refl _, by linarith [hy i]⟩
theorem ES_rival_lip {n : ℕ} (y y' : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (hy' : ∀ j, 0 ≤ y' j)
    (i : Fin n) (hi : y i = y' i) :
    |endpointSpend y i - endpointSpend y' i| ≤ ‖y - y'‖ := by
  by_cases h : 0 < y i
  · have h' : 0 < y' i := hi ▸ h
    rw [FES.ES_eq y i h, FES.ES_eq y' i h', ← hi,
      ← integral_sub (FES.integrable_g y hy i (y i) h) (FES.integrable_g y' hy' i (y i) h)]
    have := norm_integral_le_of_norm_le_const (μ := valueLaw (fun _ : Fin n => (1:ℝ)))
      (f := fun u => FES.g (y i) (highestOther y u i) - FES.g (y i) (highestOther y' u i))
      (C := ‖y - y'‖) (by
        filter_upwards [FES.ae_mem n] with u hu
        rw [Real.norm_eq_abs]
        exact le_trans (FES.g_lip _ _ _ h (FES.hO_nonneg y u i hy (fun j => (hu j).1))
          (FES.hO_nonneg y' u i hy' (fun j => (hu j).1))) (FES.hO_lip y y' u i hu))
    simpa [Real.norm_eq_abs] using this
  · have h' : ¬ 0 < y' i := hi ▸ h
    unfold endpointSpend; rw [if_neg h, if_neg h']; simp
theorem ES_own_upper {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n) (a a' : ℝ)
    (ha : 0 ≤ a) (haa : a ≤ a') :
    0 ≤ endpointSpend (Function.update y i a') i - endpointSpend (Function.update y i a) i ∧
    endpointSpend (Function.update y i a') i - endpointSpend (Function.update y i a) i ≤ a' - a := by
  have hya := FES.update_nonneg y hy i a ha
  have hya' := FES.update_nonneg y hy i a' (le_trans ha haa)
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0
    have e : endpointSpend (Function.update y i 0) i = 0 := by
      unfold endpointSpend; rw [if_neg (by simp)]
    rw [e]
    have := ES_nonneg_le _ hya' i
    simp only [Function.update_self] at this
    constructor <;> linarith [this.1, this.2]
  · have hpos' : 0 < a' := lt_of_lt_of_le hpos haa
    rw [FES.ES_eq (Function.update y i a') i (by simpa using hpos'),
      FES.ES_eq (Function.update y i a) i (by simpa using hpos)]
    simp only [Function.update_self, FES.hO_update]
    rw [← integral_sub (FES.integrable_g y hy i a' hpos') (FES.integrable_g y hy i a hpos)]
    constructor
    · apply integral_nonneg_of_ae
      filter_upwards [FES.ae_mem n] with u hu
      exact (FES.g_mono a a' _ hpos haa (FES.hO_nonneg y u i hy (fun j => (hu j).1))).1
    · have := integral_mono_ae ((FES.integrable_g y hy i a' hpos').sub
          (FES.integrable_g y hy i a hpos)) (integrable_const (a' - a)) (by
        filter_upwards [FES.ae_mem n] with u hu
        exact (FES.g_mono a a' _ hpos haa (FES.hO_nonneg y u i hy (fun j => (hu j).1))).2)
      simpa using this
theorem ES_own_lower {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n) (a a' : ℝ)
    (ha : 0 < a) (haa : a ≤ a') :
    (a' - a) * endpointSpend (Function.update y i a) i ^ 2 ≤
      a * a' * (endpointSpend (Function.update y i a') i - endpointSpend (Function.update y i a) i) := by
  have hpos' : 0 < a' := lt_of_lt_of_le ha haa
  rw [FES.ES_eq (Function.update y i a') i (by simpa using hpos'),
    FES.ES_eq (Function.update y i a) i (by simpa using ha)]
  simp only [Function.update_self, FES.hO_update]
  set μ := valueLaw (fun _ : Fin n => (1:ℝ))
  have i1 := FES.integrable_g y hy i a ha
  have i2 := FES.integrable_g y hy i a' hpos'
  have hJ : (∫ u, FES.g a (highestOther y u i) ∂μ) ^ 2 ≤ ∫ u, FES.g a (highestOther y u i) ^ 2 ∂μ :=
    FES.sq_integral_le μ _ (FES.g_cont a y i).aestronglyMeasurable (a / 4) (by
      filter_upwards [FES.ae_mem n] with u hu
      have hz := FES.hO_nonneg y u i hy (fun j => (hu j).1)
      rw [Real.norm_eq_abs, abs_of_nonneg (FES.g_nonneg a _ ha hz)]
      exact FES.g_le a _ ha hz)
  have i3 : Integrable (fun u => FES.g a (highestOther y u i) ^ 2) μ := by
    refine Integrable.of_bound ((FES.g_cont a y i).pow 2).aestronglyMeasurable ((a/4)^2) ?_
    filter_upwards [FES.ae_mem n] with u hu
    have hz := FES.hO_nonneg y u i hy (fun j => (hu j).1)
    have h1 := FES.g_nonneg a _ ha hz
    have h2 := FES.g_le a _ ha hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith
  have i4 : Integrable (fun u => FES.g a' (highestOther y u i) - FES.g a (highestOther y u i)) μ :=
    i2.sub i1
  have hmono := integral_mono_ae (i3.const_mul (a' - a)) (i4.const_mul (a * a')) (by
    filter_upwards [FES.ae_mem n] with u hu
    exact FES.g_lower a a' _ ha haa (FES.hO_nonneg y u i hy (fun j => (hu j).1)))
  rw [integral_const_mul, integral_const_mul, integral_sub i2 i1] at hmono
  have hd : 0 ≤ a' - a := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hJ hd]
theorem ES_pos {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ) (hy : ∀ j, 0 < y j) (i : Fin n) :
    0 < endpointSpend y i := by
  have hyi := hy i
  rw [FES.ES_eq y i hyi]
  set μ := valueLaw (fun _ : Fin n => (1:ℝ))
  have hnn : ∀ j, 0 ≤ y j := fun j => (hy j).le
  have hint := FES.integrable_g y hnn i (y i) hyi
  rw [integral_pos_iff_support_of_nonneg_ae (by
    filter_upwards [FES.ae_mem n] with u hu
    exact FES.g_nonneg _ _ hyi (FES.hO_nonneg y u i hnn (fun j => (hu j).1))) hint]
  set T := ∑ j, y j with hT
  have hTpos : 0 < T := lt_of_lt_of_le hyi (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i))
  set ε := min 1 (y i / (2 * T)) with hε
  have hεpos : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεT : T * ε ≤ y i / 2 := by
    have : ε ≤ y i / (2 * T) := min_le_right _ _
    calc T * ε ≤ T * (y i / (2 * T)) := mul_le_mul_of_nonneg_left this hTpos.le
      _ = y i / 2 := by field_simp
  obtain ⟨j0, hj0⟩ : ∃ j : Fin n, j ≠ i := by
    by_contra hc; push Not at hc
    have : Fintype.card (Fin n) ≤ 1 := Fintype.card_le_one_iff.2 (fun a b => by rw [hc a, hc b])
    simp at this; omega
  have hne : (Finset.univ.erase i).Nonempty := ⟨j0, by simp [hj0]⟩
  set S : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Ioo (0:ℝ) ε) with hS
  have hSsub : S ⊆ Function.support (fun u => FES.g (y i) (highestOther y u i)) := by
    intro u hu
    simp only [hS, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_true_left] at hu
    have hZ : highestOther y u i = (Finset.univ.erase i).sup' hne (fun j => y j * u j) := by
      unfold highestOther; rw [dif_pos hne]
    have hZpos : 0 < highestOther y u i := by
      rw [hZ]
      exact lt_of_lt_of_le (mul_pos (hy j0) (hu j0).1)
        (Finset.le_sup' (fun j => y j * u j) (by simp [hj0]))
    have hZlt : highestOther y u i < y i := by
      rw [hZ, Finset.sup'_lt_iff]
      intro j _
      have h1 : y j ≤ T := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j)
      have h2 : y j * u j ≤ T * ε := mul_le_mul h1 (hu j).2.le (hu j).1.le hTpos.le
      linarith
    simp only [Function.mem_support, FES.g]
    have : 0 < 1 - highestOther y u i / y i := by
      rw [sub_pos, div_lt_one hyi]; exact hZlt
    rw [max_eq_left this.le]
    exact (mul_pos hZpos this).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hSsub)
  rw [hS]
  simp only [valueLaw]
  rw [Measure.pi_pi]
  apply pos_iff_ne_zero.2
  rw [Finset.prod_ne_zero_iff]
  intro j _
  rw [ProbabilityTheory.cond_apply measurableSet_Icc,
    Set.inter_eq_right.mpr (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hε1))]
  simp [hεpos]
end AutobidSPPE
end


