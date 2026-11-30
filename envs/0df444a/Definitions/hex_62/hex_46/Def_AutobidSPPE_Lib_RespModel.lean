-- Prove2me | Definitions.hex_62.hex_46.Def_AutobidSPPE_Lib_RespModel
-- name    : AutobidSPPE_Lib_RespModel
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T06:49:55.91404+00:00
-- url     : https://prove2.me/theorems/6246889c-6863-5f0e-996b-d879828c58af
-- title:
--   Autobidding SPPE library: capped responses, positive box, and the §2.2 model
-- statement:
--   Supporting library (Chen–Morgenstern–Yang, §2.2, Lemmas 2.7 and 2.12).
--
--   **Capped endpoint response.** For nonnegative rival endpoints, $b_i(y_{-i})=\max\{a\in[0,\bar v_i]:s_i(a,y_{-i})\le\rho_i\}$ satisfies $\min\{\bar v_i,4\rho_i\}\le b_i\le\bar v_i$, is feasible, binds ($s_i=\rho_i$) when below the cap, and every larger own endpoint is infeasible. Fixed points are exactly the positive profiles with $s_i(y)\le\rho_i$ and $s_i(y)=\rho_i$ whenever $y_i<\bar v_i$. Spending is 2-Lipschitz, the response is $(U^2/\rho_i^2)$-Lipschitz in positive rivals, hence $L_r$-Lipschitz on the box $\mathcal Y=\prod_i[\underline y_i,\bar v_i]$, $\underline y_i=\min\{\bar v_i/2,2\rho_i\}$. The box is invariant under averaged response updates with steps in $(0,1]$, and every trajectory from $\prod_i[0,\bar v_i]$ enters it by time $T_0=\lceil\log2/\tau_{\min}\rceil$.
--
--   **Model (§2.2).** For $\alpha\in[0,1]^n$: $s_i(\alpha)=s_i(\bar v\alpha)$ (endpoint spending) for every deterministic single-winner tie rule, $b_i(\bar v\alpha)=\bar v_i r_i(\alpha_{-i})$, and $\alpha$ is an ex-ante Bayesian SPPE (Problem 1.1) if and only if $\alpha\in[0,1]^n$ and $r(\alpha)=\alpha$.
-- source:
--   Chen–Morgenstern–Yang, Convergent Dynamics in Second Price Autobidding Games, STOC 2027 submission #758, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/758.pdf, §2 (pp. 7–24)

import Mathlib
import Definitions.hex_99.hex_27.Def_AutobidSPPE_endpointResponse
import Definitions.hex_9e.hex_cc.Def_AutobidSPPE_endpointIterate
import Definitions.hex_e1.hex_67.Def_AutobidSPPE_endpointBox
import Definitions.hex_86.hex_77.Def_AutobidSPPE_IsCondEq
import Definitions.hex_04.hex_25.Def_AutobidSPPE_Lib_ConstES
import Definitions.hex_2e.hex_5d.Def_AutobidSPPE_spend
import Definitions.hex_7a.hex_6a.Def_AutobidSPPE_loss
import Definitions.hex_8c.hex_7b.Def_AutobidSPPE_response
import Definitions.hex_eb.hex_a0.Def_AutobidSPPE_IsBayesianSPPE
section
namespace AutobidSPPE
namespace CR
theorem own_abs {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n) (a a' : ℝ)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') :
    |endpointSpend (Function.update y i a') i - endpointSpend (Function.update y i a) i| ≤
      |a' - a| := by
  rcases le_total a a' with h | h
  · obtain ⟨h1, h2⟩ := ES_own_upper y hy i a a' ha h
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]; exact h2
  · obtain ⟨h1, h2⟩ := ES_own_upper y hy i a' a ha' h
    rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (by linarith)]; exact h2
theorem upd_nonneg {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n) (a : ℝ) (ha : 0 ≤ a) :
    ∀ j, 0 ≤ Function.update y i a j := by
  intro j
  by_cases h : j = i
  · subst h; simp [ha]
  · simp [Function.update_of_ne h, hy j]
theorem floor_pos {n : ℕ} (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i)
    (j : Fin n) : 0 < endpointFloor vbar ρ j := by
  unfold endpointFloor
  exact lt_min (by linarith [hvbar j]) (by linarith [hρ j])
theorem two_floor {n : ℕ} (vbar ρ : Fin n → ℝ) (j : Fin n) :
    2 * endpointFloor vbar ρ j = min (vbar j) (4 * ρ j) := by
  unfold endpointFloor
  rcases le_total (vbar j / 2) (2 * ρ j) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]; ring
  · rw [min_eq_right h, min_eq_right (by linarith)]; ring
end CR
theorem EB_spec {n : ℕ} (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i)
    (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n) :
    min (vbar i) (4 * ρ i) ≤ endpointResponse vbar ρ y i ∧
    endpointResponse vbar ρ y i ≤ vbar i ∧
    endpointSpend (Function.update y i (endpointResponse vbar ρ y i)) i ≤ ρ i ∧
    (endpointResponse vbar ρ y i < vbar i →
      endpointSpend (Function.update y i (endpointResponse vbar ρ y i)) i = ρ i) ∧
    (∀ a, 0 ≤ a → a ≤ vbar i → endpointSpend (Function.update y i a) i ≤ ρ i →
      a ≤ endpointResponse vbar ρ y i) ∧
    (∀ a, endpointResponse vbar ρ y i < a → a ≤ vbar i →
      ρ i < endpointSpend (Function.update y i a) i) := by
  have hv := hvbar i
  have hr := hρ i
  set S : Set ℝ := {a | a ∈ Set.Icc (0 : ℝ) (vbar i) ∧
    endpointSpend (Function.update y i a) i ≤ ρ i} with hS
  have hb : endpointResponse vbar ρ y i = sSup S := rfl
  set a0 := min (vbar i) (4 * ρ i) with ha0
  have ha0pos : 0 < a0 := lt_min hv (by linarith)
  have ha0mem : a0 ∈ S := by
    refine ⟨⟨ha0pos.le, min_le_left _ _⟩, ?_⟩
    have h1 := (ES_nonneg_le (Function.update y i a0) (CR.upd_nonneg y hy i a0 ha0pos.le) i).2
    simp only [Function.update_self] at h1
    have : a0 ≤ 4 * ρ i := min_le_right _ _
    linarith
  have hbdd : BddAbove S := ⟨vbar i, fun a ha => ha.1.2⟩
  have hne : S.Nonempty := ⟨a0, ha0mem⟩
  rw [hb]
  set b := sSup S with hbdef
  have hab : a0 ≤ b := le_csSup hbdd ha0mem
  have hbv : b ≤ vbar i := csSup_le hne (fun a ha => ha.1.2)
  have hb0 : 0 < b := lt_of_lt_of_le ha0pos hab
  have hmax : ∀ a, 0 ≤ a → a ≤ vbar i → endpointSpend (Function.update y i a) i ≤ ρ i → a ≤ b :=
    fun a h1 h2 h3 => le_csSup hbdd ⟨⟨h1, h2⟩, h3⟩
  have hfeas : endpointSpend (Function.update y i b) i ≤ ρ i := by
    by_contra hc
    have hc' := lt_of_not_ge hc
    have : b ≤ b - (endpointSpend (Function.update y i b) i - ρ i) := by
      apply csSup_le hne
      intro a ha
      have hab' : a ≤ b := le_csSup hbdd ha
      have := (ES_own_upper y hy i a b ha.1.1 hab').2
      linarith [ha.2]
    linarith
  refine ⟨hab, hbv, hfeas, ?_, hmax, ?_⟩
  · intro hlt
    by_contra hne'
    have hlt2 : endpointSpend (Function.update y i b) i < ρ i := lt_of_le_of_ne hfeas hne'
    set a := min (vbar i) (b + (ρ i - endpointSpend (Function.update y i b) i)) with ha
    have hba : b < a := lt_min hlt (by linarith)
    have h1 := (ES_own_upper y hy i b a hb0.le hba.le).2
    have h2 : a ≤ b + (ρ i - endpointSpend (Function.update y i b) i) := min_le_right _ _
    have : a ≤ b := hmax a (by linarith) (min_le_left _ _) (by linarith)
    linarith
  · intro a hba hav
    by_contra hc
    have := hmax a (by linarith) hav (le_of_not_gt hc)
    linarith
theorem EB_update {n : ℕ} (vbar ρ y : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    endpointResponse vbar ρ (Function.update y i a) i = endpointResponse vbar ρ y i := by
  unfold endpointResponse
  simp only [Function.update_idem]
theorem EB_fixed_iff {n : ℕ} (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i)
    (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n) (hyi : y i ≤ vbar i) :
    endpointResponse vbar ρ y i = y i ↔
      0 < y i ∧ endpointSpend y i ≤ ρ i ∧ (y i < vbar i → endpointSpend y i = ρ i) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := EB_spec vbar ρ hvbar hρ y hy i
  have hupd : Function.update y i (y i) = y := Function.update_eq_self i y
  have hmin : 0 < min (vbar i) (4 * ρ i) := lt_min (hvbar i) (by linarith [hρ i])
  constructor
  · intro h
    rw [h] at h1 h3 h4
    rw [hupd] at h3 h4
    exact ⟨lt_of_lt_of_le hmin h1, h3, h4⟩
  · rintro ⟨hp, hs, hc⟩
    have hle : y i ≤ endpointResponse vbar ρ y i := h5 (y i) hp.le hyi (by rw [hupd]; exact hs)
    by_contra hne
    have hlt : y i < endpointResponse vbar ρ y i := lt_of_le_of_ne hle (Ne.symm hne)
    have hyv : y i < vbar i := lt_of_lt_of_le hlt h2
    have hroot := hc hyv
    have hlow := ES_own_lower y hy i (y i) (endpointResponse vbar ρ y i) hp hle
    rw [hupd, hroot] at hlow
    have hpos : 0 < (endpointResponse vbar ρ y i - y i) * ρ i ^ 2 :=
      mul_pos (sub_pos.mpr hlt) (by have := hρ i; positivity)
    have hneg : y i * endpointResponse vbar ρ y i *
        (endpointSpend (Function.update y i (endpointResponse vbar ρ y i)) i - ρ i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le (by linarith)) (by linarith)
    linarith
theorem ES_lip2 {n : ℕ} (y y' : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (hy' : ∀ j, 0 ≤ y' j)
    (i : Fin n) : |endpointSpend y i - endpointSpend y' i| ≤ 2 * ‖y - y'‖ := by
  set z := Function.update y i (y' i) with hzdef
  have hz : ∀ j, 0 ≤ z j := CR.upd_nonneg y hy i _ (hy' i)
  have h1 : |endpointSpend z i - endpointSpend y i| ≤ |y' i - y i| := by
    have := CR.own_abs y hy i (y i) (y' i) (hy i) (hy' i)
    rwa [Function.update_eq_self] at this
  have h2 : |endpointSpend z i - endpointSpend y' i| ≤ ‖z - y'‖ :=
    ES_rival_lip z y' hz hy' i (by simp [z])
  have h3 : ‖z - y'‖ ≤ ‖y - y'‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp [z]
    · have : (z - y') j = (y - y') j := by simp [z, Function.update_of_ne hj]
      rw [this]; exact norm_le_pi_norm (y - y') j
  have h4 : |y' i - y i| ≤ ‖y - y'‖ := by
    have := norm_le_pi_norm (y - y') i
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm] at this; exact this
  have h5 := abs_sub_le (endpointSpend y i) (endpointSpend z i) (endpointSpend y' i)
  rw [abs_sub_comm (endpointSpend y i) (endpointSpend z i)] at h5
  linarith
theorem EB_lip {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (i : Fin n) (w w' : Fin n → ℝ) (hw : ∀ j, j ≠ i → 0 < w j) (hw' : ∀ j, j ≠ i → 0 < w' j) :
    |endpointResponse vbar ρ w i - endpointResponse vbar ρ w' i| ≤
      supU vhat ^ 2 / ρ i ^ 2 * ‖fun j : {j : Fin n // j ≠ i} => w j - w' j‖ := by
  have hn1 : 1 ≤ n := by omega
  have hvpos : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨hU, hUle⟩ := supU_spec hn1 vhat hvpos
  have hvb : ∀ i, 0 < vbar i := fun i => (hvbar i).1
  have one : ∀ (w w' : Fin n → ℝ), (∀ j, j ≠ i → 0 < w j) → (∀ j, j ≠ i → 0 < w' j) →
      endpointResponse vbar ρ w' i < endpointResponse vbar ρ w i →
      (endpointResponse vbar ρ w i - endpointResponse vbar ρ w' i) * ρ i ^ 2 ≤
        supU vhat ^ 2 * ‖fun j : {j : Fin n // j ≠ i} => w j - w' j‖ := by
    intro w w' hw hw' hlt
    set p := Function.update w i 0 with hpdef
    set p' := Function.update w' i 0 with hp'def
    have hp : ∀ j, 0 ≤ p j := fun j => by
      by_cases h : j = i
      · subst h; simp [p]
      · simp [p, Function.update_of_ne h, (hw j h).le]
    have hp' : ∀ j, 0 ≤ p' j := fun j => by
      by_cases h : j = i
      · subst h; simp [p']
      · simp [p', Function.update_of_ne h, (hw' j h).le]
    have e1 : endpointResponse vbar ρ w i = endpointResponse vbar ρ p i := (EB_update vbar ρ w i 0).symm
    have e1' : endpointResponse vbar ρ w' i = endpointResponse vbar ρ p' i :=
      (EB_update vbar ρ w' i 0).symm
    rw [e1, e1'] at hlt ⊢
    set u := endpointResponse vbar ρ p i with hu
    set u' := endpointResponse vbar ρ p' i with hu'
    obtain ⟨a1, a2, a3, -, -, -⟩ := EB_spec vbar ρ hvb hρ p hp i
    obtain ⟨b1, b2, -, b4, -, -⟩ := EB_spec vbar ρ hvb hρ p' hp' i
    have hu'pos : 0 < u' := lt_of_lt_of_le (lt_min (hvb i) (by linarith [hρ i])) b1
    have hroot : endpointSpend (Function.update p' i u') i = ρ i := b4 (lt_of_lt_of_le hlt a2)
    have hlow := ES_own_lower p' hp' i u' u hu'pos hlt.le
    rw [hroot] at hlow
    have hriv : |endpointSpend (Function.update p' i u) i - endpointSpend (Function.update p i u) i| ≤
        ‖fun j : {j : Fin n // j ≠ i} => w j - w' j‖ := by
      refine le_trans (ES_rival_lip _ _ (CR.upd_nonneg p' hp' i u (by linarith))
        (CR.upd_nonneg p hp i u (by linarith)) i (by simp)) ?_
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun j => ?_)
      by_cases hj : j = i
      · subst hj; simp
      · have : (Function.update p' i u - Function.update p i u) j = -(w j - w' j) := by
          simp [p, p', Function.update_of_ne hj]
        rw [this, norm_neg]
        exact norm_le_pi_norm (fun j : {j : Fin n // j ≠ i} => w j - w' j) ⟨j, hj⟩
    have hUu : u' * u ≤ supU vhat ^ 2 := by
      have h1 : u ≤ supU vhat := le_trans a2 (le_trans (hvbar i).2 (hUle i))
      have h2 : u' ≤ supU vhat := le_trans b2 (le_trans (hvbar i).2 (hUle i))
      have h3 : 0 ≤ u := by linarith
      calc u' * u ≤ supU vhat * supU vhat := mul_le_mul h2 h1 h3 hU.le
        _ = supU vhat ^ 2 := by ring
    set D := endpointSpend (Function.update p' i u) i - ρ i with hD
    have hD1 : D ≤ ‖fun j : {j : Fin n // j ≠ i} => w j - w' j‖ := by
      have := le_abs_self (endpointSpend (Function.update p' i u) i - endpointSpend (Function.update p i u) i)
      linarith
    have hposl : 0 < (u - u') * ρ i ^ 2 := mul_pos (sub_pos.mpr hlt) (by have := hρ i; positivity)
    have hD0 : 0 ≤ D := by
      by_contra hc
      have : u' * u * D < 0 := mul_neg_of_pos_of_neg (by nlinarith) (lt_of_not_ge hc)
      linarith
    calc (u - u') * ρ i ^ 2 ≤ u' * u * D := hlow
      _ ≤ supU vhat ^ 2 * D := mul_le_mul_of_nonneg_right hUu hD0
      _ ≤ supU vhat ^ 2 * ‖fun j : {j : Fin n // j ≠ i} => w j - w' j‖ :=
        mul_le_mul_of_nonneg_left hD1 (sq_nonneg _)
  have hρ2 : 0 < ρ i ^ 2 := by have := hρ i; positivity
  have hRsym : ‖fun j : {j : Fin n // j ≠ i} => w' j - w j‖ =
      ‖fun j : {j : Fin n // j ≠ i} => w j - w' j‖ := by
    have : (fun j : {j : Fin n // j ≠ i} => w' j - w j) = -(fun j : {j : Fin n // j ≠ i} => w j - w' j) := by
      funext j; simp
    rw [this, norm_neg]
  have hR0 := norm_nonneg (fun j : {j : Fin n // j ≠ i} => w j - w' j)
  rcases lt_trichotomy (endpointResponse vbar ρ w' i) (endpointResponse vbar ρ w i) with h | h | h
  · have := one w w' hw hw' h
    rw [abs_of_pos (sub_pos.mpr h), div_mul_eq_mul_div, le_div_iff₀ hρ2]
    linarith
  · rw [h, sub_self, abs_zero]; positivity
  · have := one w' w hw' hw h
    rw [hRsym] at this
    rw [abs_of_neg (sub_neg.mpr h), div_mul_eq_mul_div, le_div_iff₀ hρ2]
    linarith
theorem EB_lip_box {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (y z : Fin n → ℝ) (hy : y ∈ endpointBox vbar ρ) (hz : z ∈ endpointBox vbar ρ) (i : Fin n) :
    |endpointResponse vbar ρ y i - endpointResponse vbar ρ z i| ≤ Lr vhat ρ * ‖y - z‖ := by
  have hy' : ∀ j, endpointFloor vbar ρ j ≤ y j ∧ y j ≤ vbar j := hy
  have hz' : ∀ j, endpointFloor vbar ρ j ≤ z j ∧ z j ≤ vbar j := hz
  have hvb : ∀ i, 0 < vbar i := fun i => (hvbar i).1
  have hyp : ∀ j, 0 < y j := fun j => lt_of_lt_of_le (CR.floor_pos vbar ρ hvb hρ j) (hy' j).1
  have hzp : ∀ j, 0 < z j := fun j => lt_of_lt_of_le (CR.floor_pos vbar ρ hvb hρ j) (hz' j).1
  have h1 := EB_lip hn vbar vhat ρ hvbar hρ i y z (fun j _ => hyp j) (fun j _ => hzp j)
  have hR : ‖fun j : {j : Fin n // j ≠ i} => y j - z j‖ ≤ ‖y - z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun j => by simpa using norm_le_pi_norm (y - z) j.1)
  have hvpos : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨hL1, hL⟩ := Lr_spec (by omega) vhat ρ hvpos hρ
  calc |endpointResponse vbar ρ y i - endpointResponse vbar ρ z i|
      ≤ supU vhat ^ 2 / ρ i ^ 2 * ‖fun j : {j : Fin n // j ≠ i} => y j - z j‖ := h1
    _ ≤ Lr vhat ρ * ‖y - z‖ := mul_le_mul (hL i) hR (norm_nonneg _) (by linarith)
theorem box_pos {n : ℕ} (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i)
    (y : Fin n → ℝ) (hy : y ∈ endpointBox vbar ρ) (i : Fin n) :
    0 < endpointFloor vbar ρ i ∧ 0 < y i ∧ y i ≤ vbar i ∧
    2 * endpointFloor vbar ρ i = min (vbar i) (4 * ρ i) ∧
    endpointFloor vbar ρ i ≤ vbar i / 2 := by
  have hy' : ∀ j, endpointFloor vbar ρ j ≤ y j ∧ y j ≤ vbar j := hy
  have hf := CR.floor_pos vbar ρ hvbar hρ i
  exact ⟨hf, lt_of_lt_of_le hf (hy' i).1, (hy' i).2, CR.two_floor vbar ρ i, min_le_left _ _⟩
theorem box_invariant {n : ℕ} (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i)
    (τ : Fin n → ℝ) (hτ : ∀ i, 0 < τ i ∧ τ i ≤ 1) (y : Fin n → ℝ) (hy : y ∈ endpointBox vbar ρ) :
    (fun i => (1 - τ i) * y i + τ i * endpointResponse vbar ρ y i) ∈ endpointBox vbar ρ := by
  have hy' : ∀ j, endpointFloor vbar ρ j ≤ y j ∧ y j ≤ vbar j := hy
  have hfl := CR.floor_pos vbar ρ hvbar hρ
  have hnn : ∀ j, 0 ≤ y j := fun j => le_trans (hfl j).le (hy' j).1
  simp only [endpointBox, Set.mem_ofPred_eq]
  intro i
  obtain ⟨b1, b2, -⟩ := EB_spec vbar ρ hvbar hρ y hnn i
  rw [← CR.two_floor vbar ρ i] at b1
  obtain ⟨c1, c2⟩ := hy' i
  have ht0 := (hτ i).1
  have ht1 := (hτ i).2
  have hf := hfl i
  have p1 := mul_le_mul_of_nonneg_left c1 (sub_nonneg.2 ht1)
  have p2 := mul_le_mul_of_nonneg_left b1 ht0.le
  have p3 := mul_le_mul_of_nonneg_left c2 (sub_nonneg.2 ht1)
  have p4 := mul_le_mul_of_nonneg_left b2 ht0.le
  constructor
  · nlinarith
  · nlinarith
theorem box_entry {n : ℕ} (hn : 1 ≤ n) (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i)
    (hρ : ∀ i, 0 < ρ i) (τ : Fin n → ℝ) (hτ : ∀ i, 0 < τ i ∧ τ i ≤ 1)
    (y0 : Fin n → ℝ) (hy0 : ∀ i, 0 ≤ y0 i ∧ y0 i ≤ vbar i) (t : ℕ) (ht : T0 τ ≤ t) :
    endpointIterate vbar ρ τ y0 t ∈ endpointBox vbar ρ := by
  have hfl := CR.floor_pos vbar ρ hvbar hρ
  have key : ∀ t : ℕ, ∀ j, (0 ≤ endpointIterate vbar ρ τ y0 t j ∧
      endpointIterate vbar ρ τ y0 t j ≤ vbar j) ∧
      2 * endpointFloor vbar ρ j * (1 - (1 - τ j) ^ t) ≤ endpointIterate vbar ρ τ y0 t j := by
    intro t
    induction t with
    | zero =>
      intro j
      have e : endpointIterate vbar ρ τ y0 0 j = y0 j := rfl
      rw [e]
      refine ⟨hy0 j, by simp [(hy0 j).1]⟩
    | succ t ih =>
      intro j
      have hnn : ∀ k, 0 ≤ endpointIterate vbar ρ τ y0 t k := fun k => (ih k).1.1
      obtain ⟨b1, b2, -⟩ := EB_spec vbar ρ hvbar hρ _ hnn j
      rw [← CR.two_floor vbar ρ j] at b1
      have e : endpointIterate vbar ρ τ y0 (t + 1) j = (1 - τ j) * endpointIterate vbar ρ τ y0 t j +
          τ j * endpointResponse vbar ρ (endpointIterate vbar ρ τ y0 t) j := rfl
      rw [e]
      obtain ⟨⟨c1, c2⟩, c3⟩ := ih j
      have ht0 := (hτ j).1
      have ht1 := (hτ j).2
      have hf := hfl j
      have p1 := mul_le_mul_of_nonneg_left c3 (sub_nonneg.2 ht1)
      have p2 := mul_le_mul_of_nonneg_left b1 ht0.le
      have p3 := mul_le_mul_of_nonneg_left c2 (sub_nonneg.2 ht1)
      have p4 := mul_le_mul_of_nonneg_left b2 ht0.le
      have p5 := mul_nonneg (sub_nonneg.2 ht1) c1
      have hid : 2 * endpointFloor vbar ρ j * (1 - (1 - τ j) ^ (t + 1)) =
          (1 - τ j) * (2 * endpointFloor vbar ρ j * (1 - (1 - τ j) ^ t)) +
            τ j * (2 * endpointFloor vbar ρ j) := by ring
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [hid]; linarith
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hmin_pos : 0 < tauMin τ := by
    obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := τ)
    unfold tauMin; rw [← hk]; exact (hτ k).1
  have hmin_le : ∀ j, tauMin τ ≤ τ j := fun j => ciInf_le (Set.finite_range _).bddBelow j
  have hT : Real.log 2 / tauMin τ ≤ (t : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast ht)
  simp only [endpointBox, Set.mem_ofPred_eq]
  intro j
  obtain ⟨⟨c1, c2⟩, c3⟩ := key t j
  refine ⟨?_, c2⟩
  have hq : (1 - τ j) ^ t ≤ 1 / 2 := by
    have h1 : 1 - τ j ≤ Real.exp (-τ j) := by have := Real.add_one_le_exp (-τ j); linarith
    have h2 : (1 - τ j) ^ t ≤ Real.exp (-τ j) ^ t :=
      pow_le_pow_left₀ (by linarith [(hτ j).2]) h1 t
    rw [← Real.exp_nat_mul] at h2
    have h3 : Real.log 2 ≤ (t : ℝ) * τ j := by
      have := mul_le_mul hT (hmin_le j) hmin_pos.le (Nat.cast_nonneg t)
      rwa [div_mul_cancel₀ _ hmin_pos.ne'] at this
    have h4 : Real.exp ((t : ℝ) * -τ j) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at h4
    linarith
  have hf := hfl j
  have := mul_le_mul_of_nonneg_left hq (by linarith : (0:ℝ) ≤ 2 * endpointFloor vbar ρ j)
  nlinarith
end AutobidSPPE
end

section
open MeasureTheory ProbabilityTheory Set
open scoped Pointwise
namespace AutobidSPPE.MO
noncomputable abbrev P : Measure ℝ := cond volume (Icc (0:ℝ) 1)
instance P_prob : IsProbabilityMeasure P :=
  cond_isProbabilityMeasure_of_finite (by simp) (by simp)
lemma P_singleton (c : ℝ) : P {c} = 0 := by
  rw [cond_apply measurableSet_Icc]
  apply le_antisymm _ bot_le
  calc (volume (Icc (0:ℝ) 1))⁻¹ * volume (Icc 0 1 ∩ {c}) ≤ (volume (Icc (0:ℝ) 1))⁻¹ * volume ({c} : Set ℝ) := by
        gcongr; exact inter_subset_right
    _ = 0 := by simp
lemma ae_P_mem : ∀ᵐ t ∂P, t ∈ Icc (0:ℝ) 1 := ae_cond_mem measurableSet_Icc
lemma P_Ioo (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : P (Ioo a b) = ENNReal.ofReal (b - a) := by
  rw [cond_apply measurableSet_Icc]
  have : Icc (0:ℝ) 1 ∩ Ioo a b = Ioo a b := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Ioo]; constructor
    · intro h; exact h.2
    · intro h; exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩
  rw [this]; simp
lemma P_Ioi (d : ℝ) (hd : 0 ≤ d) : (P (Ioi d)).toReal = max (1 - d) 0 := by
  rw [cond_apply measurableSet_Icc]
  rcases le_or_gt d 1 with h | h
  · have : Icc (0:ℝ) 1 ∩ Ioi d = Ioc d 1 := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]; constructor
      · intro h; exact ⟨h.2, h.1.2⟩
      · intro h; exact ⟨⟨by linarith [h.1], h.2⟩, h.1⟩
    rw [this]; simp [max_eq_left (by linarith : (0:ℝ) ≤ 1 - d), h]
  · have : Icc (0:ℝ) 1 ∩ Ioi d = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_empty_iff_false, iff_false]
      intro h'; linarith [h'.1.2, h'.2]
    rw [this]; simp [max_eq_right (by linarith : 1 - d ≤ 0)]
variable {n : ℕ}
noncomputable abbrev L1 (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => P)
lemma valueLaw_one : valueLaw (fun _ : Fin n => (1:ℝ)) = L1 n := rfl
lemma ae_L1_mem : ∀ᵐ u ∂(L1 n), ∀ j, u j ∈ Icc (0:ℝ) 1 := by
  rw [ae_all_iff]; intro j
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => P) (i := j)).eventually ae_P_mem
lemma measurable_Z (y : Fin n → ℝ) (i : Fin n) : Measurable (fun u : Fin n → ℝ => highestOther y u i) := by
  unfold highestOther
  by_cases h : (Finset.univ.erase i).Nonempty
  · simp only [h, dite_true]
    have := Finset.measurable_sup' h (f := fun j (u : Fin n → ℝ) => y j * u j) (fun j _ => by fun_prop)
    convert this using 1; ext u; simp [Finset.sup'_apply]
  · simp only [h, dite_false]; exact measurable_const
lemma Z_update (y u : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    highestOther y (Function.update u i t) i = highestOther y u i := by
  unfold highestOther
  split_ifs with h
  · apply Finset.sup'_congr _ rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rfl
lemma Z_nonneg (y u : Fin n → ℝ) (i : Fin n) (hy : ∀ j, 0 ≤ y j) (hu : ∀ j, 0 ≤ u j) :
    0 ≤ highestOther y u i := by
  unfold highestOther
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact le_trans (mul_nonneg (hy j) (hu j)) (Finset.le_sup' (fun j => y j * u j) hj)
  · rfl
lemma le_Z (y u : Fin n → ℝ) (i j : Fin n) (hj : j ≠ i) : y j * u j ≤ highestOther y u i := by
  unfold highestOther
  have h : (Finset.univ.erase i).Nonempty := ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩⟩
  rw [dif_pos h]
  exact Finset.le_sup' (fun j => y j * u j) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
lemma Z_le (y u : Fin n → ℝ) (i : Fin n) (c : ℝ) (hc : 0 ≤ c) (h : ∀ j, j ≠ i → y j * u j ≤ c) :
    highestOther y u i ≤ c := by
  unfold highestOther
  split_ifs with hne
  · exact Finset.sup'_le _ _ (fun j hj => h j (Finset.ne_of_mem_erase hj))
  · exact hc
lemma Z_le' (y u : Fin n → ℝ) (i : Fin n) (c : ℝ) (hne : (Finset.univ.erase i).Nonempty)
    (h : ∀ j, j ≠ i → y j * u j ≤ c) : highestOther y u i ≤ c := by
  unfold highestOther
  rw [dif_pos hne]
  exact Finset.sup'_le _ _ (fun j hj => h j (Finset.ne_of_mem_erase hj))
def Φ (i : Fin n) : (Fin n → ℝ) × ℝ → (Fin n → ℝ) := fun p => Function.update p.1 i p.2
lemma measurable_Φ (i : Fin n) : Measurable (Φ i) := measurable_update'
lemma map_Φ (i : Fin n) : ((L1 n).prod P).map (Φ i) = L1 n := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_Φ i) (MeasurableSet.univ_pi hs)]
  have hpre : Φ i ⁻¹' (univ.pi s) = (univ.pi (Function.update s i univ)) ×ˢ s i := by
    ext ⟨x, t⟩
    simp only [Φ, mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; simp
        · have := h j; rw [Function.update_of_ne hj] at this; rw [Function.update_of_ne hj]; exact this
      · have := h i; simpa using this
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · have := h1 j; rw [Function.update_of_ne hj] at this; rw [Function.update_of_ne hj]; exact this
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => P (Function.update s i univ j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => P (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
lemma integral_L1_split (i : Fin n) (g : (Fin n → ℝ) → ℝ) (hg : AEStronglyMeasurable g (L1 n))
    (hgi : Integrable g (L1 n)) :
    ∫ u, g u ∂(L1 n) = ∫ x, ∫ t, g (Function.update x i t) ∂P ∂(L1 n) := by
  have hg' : AEStronglyMeasurable g (((L1 n).prod P).map (Φ i)) := by rwa [map_Φ i]
  have hgi' : Integrable g (((L1 n).prod P).map (Φ i)) := by rwa [map_Φ i]
  conv_lhs => rw [← map_Φ i]
  rw [integral_map (measurable_Φ i).aemeasurable hg']
  rw [integral_prod]
  · rfl
  · exact (integrable_map_measure hg' (measurable_Φ i).aemeasurable).1 hgi'
lemma L1_apply_split (i : Fin n) (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    L1 n A = ∫⁻ x, P {t | Function.update x i t ∈ A} ∂(L1 n) := by
  conv_lhs => rw [← map_Φ i]
  rw [Measure.map_apply (measurable_Φ i) hA, Measure.prod_apply ((measurable_Φ i) hA)]
  rfl
lemma ae_ne_tie (y : Fin n → ℝ) (i : Fin n) (hyi : 0 < y i) :
    ∀ᵐ u ∂(L1 n), y i * u i ≠ highestOther y u i := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have hA : MeasurableSet {u : Fin n → ℝ | y i * u i = highestOther y u i} :=
    measurableSet_eq_fun (by fun_prop) (measurable_Z y i)
  rw [L1_apply_split i _ hA]
  apply lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall _)
  intro x
  have : {t : ℝ | Function.update x i t ∈ {u : Fin n → ℝ | y i * u i = highestOther y u i}} =
      {highestOther y x i / y i} := by
    ext t
    simp only [mem_setOf_eq, Function.update_self, Z_update, mem_singleton_iff]
    constructor
    · intro h; field_simp; linarith
    · intro h; rw [h]; field_simp
  simp only [Pi.zero_apply]
  rw [this]; exact P_singleton _
lemma ae_L1_ne (i : Fin n) (c : ℝ) : ∀ᵐ u ∂(L1 n), u i ≠ c := by
  have := (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => P) (i := i)).eventually
    (show ∀ᵐ t ∂P, t ≠ c from by rw [ae_iff]; simp only [ne_eq, not_not]; exact P_singleton c)
  exact this
lemma mul_assoc_swap (α vbar u : Fin n → ℝ) :
    (fun k => α k * (vbar k * u k)) = fun k => (fun j => vbar j * α j) k * u k := by
  funext k; ring
lemma winner_scale (tie : TieRule n) (α vbar u : Fin n → ℝ) :
    winner tie α (fun j => vbar j * u j) = winner tie (fun j => vbar j * α j) u := by
  unfold winner
  have h := mul_assoc_swap α vbar u
  have : ∀ k, α k * (vbar k * u k) = (vbar k * α k) * u k := fun k => congrFun h k
  simp only [this]
lemma alloc_scale (tie : TieRule n) (α vbar u : Fin n → ℝ) (i : Fin n) :
    alloc tie α (fun j => vbar j * u j) i = alloc tie (fun j => vbar j * α j) u i := by
  unfold alloc; rw [winner_scale]
lemma Z_scale (α vbar u : Fin n → ℝ) (i : Fin n) :
    highestOther α (fun j => vbar j * u j) i = highestOther (fun j => vbar j * α j) u i := by
  unfold highestOther
  have : ∀ k, α k * (vbar k * u k) = (vbar k * α k) * u k := fun k => by ring
  simp only [this]
lemma map_P (c : ℝ) (hc : 0 < c) : P.map (fun t => c * t) = cond volume (Icc 0 c) := by
  ext A hA
  rw [Measure.map_apply (measurable_const_mul c) hA, cond_apply measurableSet_Icc,
    cond_apply measurableSet_Icc]
  have : Icc (0:ℝ) 1 ∩ (fun t => c * t) ⁻¹' A = (fun t => c * t) ⁻¹' (Icc 0 c ∩ A) := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_preimage]
    constructor
    · rintro ⟨⟨h0, h1⟩, hA⟩
      exact ⟨⟨by positivity, by nlinarith⟩, hA⟩
    · rintro ⟨⟨h0, h1⟩, hA⟩
      refine ⟨⟨?_, ?_⟩, hA⟩
      · by_contra hneg; push Not at hneg; nlinarith
      · by_contra hneg; push Not at hneg; nlinarith
  rw [this, Real.volume_preimage_mul_left hc.ne']
  simp only [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  rw [abs_inv, abs_of_pos hc, ENNReal.ofReal_inv_of_pos hc]
noncomputable def scaleE (vbar : Fin n → ℝ) (hv : ∀ j, 0 < vbar j) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  MeasurableEquiv.piCongrRight (fun j => (Homeomorph.mulLeft₀ (vbar j) (hv j).ne').toMeasurableEquiv)
lemma scaleE_apply (vbar : Fin n → ℝ) (hv : ∀ j, 0 < vbar j) (u : Fin n → ℝ) :
    scaleE vbar hv u = fun j => vbar j * u j := rfl
lemma valueLaw_eq (vbar : Fin n → ℝ) (hv : ∀ j, 0 < vbar j) :
    valueLaw vbar = (L1 n).map (scaleE vbar hv) := by
  have : (scaleE vbar hv : (Fin n → ℝ) → (Fin n → ℝ)) = fun u j => vbar j * u j := rfl
  rw [this]
  unfold valueLaw
  rw [Measure.pi_map_pi (fun j => (measurable_const_mul (vbar j)).aemeasurable)]
  congr 1; funext j; rw [map_P _ (hv j)]
lemma integral_valueLaw (vbar : Fin n → ℝ) (hv : ∀ j, 0 < vbar j) (f : (Fin n → ℝ) → ℝ) :
    ∫ v, f v ∂(valueLaw vbar) = ∫ u, f (fun j => vbar j * u j) ∂(L1 n) := by
  rw [valueLaw_eq vbar hv, integral_map_equiv]; rfl
noncomputable def SU (tie : TieRule n) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∫ u, alloc tie y u i * highestOther y u i ∂(L1 n)
noncomputable def VU (tie : TieRule n) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∫ u, alloc tie y u i * u i ∂(L1 n)
lemma spend_eq_SU (vbar : Fin n → ℝ) (hv : ∀ j, 0 < vbar j) (tie : TieRule n) (α : Fin n → ℝ)
    (i : Fin n) : spend vbar tie α i = SU tie (fun j => vbar j * α j) i := by
  unfold spend SU
  rw [integral_valueLaw vbar hv]
  congr 1; funext u; rw [alloc_scale, Z_scale]
lemma loss_eq_VU (vbar : Fin n → ℝ) (hv : ∀ j, 0 < vbar j) (tie : TieRule n) (α : Fin n → ℝ)
    (i : Fin n) : loss vbar tie α i = - (vbar i * VU tie (fun j => vbar j * α j) i) := by
  unfold loss VU
  rw [integral_valueLaw vbar hv, ← integral_const_mul]
  congr 2; funext u; rw [alloc_scale]; ring
lemma univ_erase_nonempty (hn : 2 ≤ n) (i : Fin n) : (Finset.univ.erase i).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]; omega
lemma winner_max (tie : TieRule n) (y u : Fin n → ℝ) (i : Fin n) :
    ∀ k, y k * u k ≤ y (winner tie y u) * u (winner tie y u) := by
  have hne : (Finset.univ.filter fun j => ∀ k, y k * u k ≤ y j * u j).Nonempty := by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => y j * u j) ⟨i, Finset.mem_univ _⟩
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k => hj k (Finset.mem_univ _)⟩⟩
  exact (Finset.mem_filter.1 (tie.pick_mem _ hne)).2
lemma alloc_of_lt (tie : TieRule n) (y u : Fin n → ℝ) (i : Fin n)
    (h : highestOther y u i < y i * u i) : alloc tie y u i = 1 := by
  unfold alloc winner
  have hS : (Finset.univ.filter fun j => ∀ k, y k * u k ≤ y j * u j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hji
      have h1 := le_Z y u i j hji
      have h2 := hj i
      linarith
    · rintro rfl k
      by_cases hk : k = j
      · rw [hk]
      · exact le_trans (le_Z y u j k hk) h.le
  rw [hS]
  have := tie.pick_mem {i} (Finset.singleton_nonempty i)
  rw [Finset.mem_singleton] at this
  simp [this]
lemma Z_le_of_winner (hn : 2 ≤ n) (tie : TieRule n) (y u : Fin n → ℝ) (i : Fin n)
    (h : winner tie y u = i) : highestOther y u i ≤ y i * u i := by
  have := winner_max tie y u i
  rw [h] at this
  exact Z_le' y u i _ (univ_erase_nonempty hn i) (fun j _ => this j)
lemma alloc_of_gt (hn : 2 ≤ n) (tie : TieRule n) (y u : Fin n → ℝ) (i : Fin n)
    (h : y i * u i < highestOther y u i) : alloc tie y u i = 0 := by
  unfold alloc
  rw [if_neg]
  intro hw
  have := Z_le_of_winner hn tie y u i hw
  linarith
lemma alloc_ae (hn : 2 ≤ n) (tie : TieRule n) (y : Fin n → ℝ) (i : Fin n) (hyi : 0 < y i) :
    ∀ᵐ u ∂(L1 n), alloc tie y u i = if highestOther y u i < y i * u i then 1 else 0 := by
  filter_upwards [ae_ne_tie y i hyi] with u hu
  split_ifs with h
  · exact alloc_of_lt tie y u i h
  · exact alloc_of_gt hn tie y u i (lt_of_le_of_ne (not_lt.1 h) hu)
lemma alloc_cases (tie : TieRule n) (y u : Fin n → ℝ) (i : Fin n) :
    alloc tie y u i = 0 ∨ alloc tie y u i = 1 := by
  unfold alloc; split_ifs <;> simp
lemma Z_le_sum (y u : Fin n → ℝ) (i : Fin n) (hy : ∀ j, 0 ≤ y j) (hu : ∀ j, u j ∈ Icc (0:ℝ) 1) :
    highestOther y u i ≤ ∑ j, y j := by
  apply Z_le y u i _ (Finset.sum_nonneg (fun j _ => hy j))
  intro j _
  calc y j * u j ≤ y j * 1 := mul_le_mul_of_nonneg_left (hu j).2 (hy j)
    _ = y j := mul_one _
    _ ≤ ∑ j, y j := Finset.single_le_sum (fun j _ => hy j) (Finset.mem_univ j)
lemma Z_update_y (y u : Fin n → ℝ) (i : Fin n) (c : ℝ) :
    highestOther (Function.update y i c) u i = highestOther y u i := by
  unfold highestOther
  split_ifs with h
  · apply Finset.sup'_congr _ rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rfl
noncomputable def gS (y : Fin n → ℝ) (i : Fin n) (u : Fin n → ℝ) : ℝ :=
  if highestOther y u i < y i * u i then highestOther y u i else 0
noncomputable def gV (y : Fin n → ℝ) (i : Fin n) (u : Fin n → ℝ) : ℝ :=
  if highestOther y u i < y i * u i then u i else 0
lemma measurable_gS (y : Fin n → ℝ) (i : Fin n) : Measurable (gS y i) :=
  Measurable.ite (measurableSet_lt (measurable_Z y i) (by fun_prop)) (measurable_Z y i) measurable_const
lemma measurable_gV (y : Fin n → ℝ) (i : Fin n) : Measurable (gV y i) :=
  Measurable.ite (measurableSet_lt (measurable_Z y i) (by fun_prop)) (by fun_prop) measurable_const
lemma integrable_gS (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n) : Integrable (gS y i) (L1 n) := by
  refine Integrable.of_bound (measurable_gS y i).aestronglyMeasurable (∑ j, y j) ?_
  filter_upwards [ae_L1_mem] with u hu
  have h0 := Z_nonneg y u i hy (fun j => (hu j).1)
  have h1 := Z_le_sum y u i hy hu
  unfold gS; split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  · simp only [norm_zero]; linarith
lemma integrable_gV (y : Fin n → ℝ) (i : Fin n) : Integrable (gV y i) (L1 n) := by
  refine Integrable.of_bound (measurable_gV y i).aestronglyMeasurable 1 ?_
  filter_upwards [ae_L1_mem] with u hu
  unfold gV; split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (hu i).1]; exact (hu i).2
  · simp
lemma SU_eq_int (hn : 2 ≤ n) (tie : TieRule n) (y : Fin n → ℝ) (i : Fin n) (hyi : 0 < y i) :
    SU tie y i = ∫ u, gS y i u ∂(L1 n) := by
  unfold SU
  apply integral_congr_ae
  filter_upwards [alloc_ae hn tie y i hyi] with u hu
  rw [hu]; unfold gS; split_ifs <;> simp
lemma VU_eq_int (hn : 2 ≤ n) (tie : TieRule n) (y : Fin n → ℝ) (i : Fin n) (hyi : 0 < y i) :
    VU tie y i = ∫ u, gV y i u ∂(L1 n) := by
  unfold VU
  apply integral_congr_ae
  filter_upwards [alloc_ae hn tie y i hyi] with u hu
  rw [hu]; unfold gV; split_ifs <;> simp
lemma winner_of_alloc (tie : TieRule n) (y u : Fin n → ℝ) (i : Fin n) (h : alloc tie y u i ≠ 0) :
    winner tie y u = i := by
  unfold alloc at h; split_ifs at h with hw
  · exact hw
  · exact absurd rfl h
lemma SU_eq_ES (hn : 2 ≤ n) (tie : TieRule n) (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n) :
    SU tie y i = endpointSpend y i := by
  unfold endpointSpend
  rw [valueLaw_one]
  split_ifs with hyi
  · rw [SU_eq_int hn tie y i hyi, integral_L1_split i (gS y i) (measurable_gS y i).aestronglyMeasurable
      (integrable_gS y hy i)]
    apply integral_congr_ae
    filter_upwards [ae_L1_mem] with x hx
    have hZ : 0 ≤ highestOther y x i := Z_nonneg y x i hy (fun j => (hx j).1)
    have hfun : (fun t => gS y i (Function.update x i t)) =
        (Ioi (highestOther y x i / y i)).indicator (fun _ => highestOther y x i) := by
      funext t
      simp only [gS, Z_update, Function.update_self, indicator, mem_Ioi]
      congr 1
      rw [div_lt_iff₀ hyi, mul_comm]
    rw [hfun, integral_indicator_const _ measurableSet_Ioi, measureReal_def,
      P_Ioi _ (div_nonneg hZ hyi.le), smul_eq_mul, mul_comm]
  · have hyi0 : y i = 0 := le_antisymm (not_lt.1 hyi) (hy i)
    unfold SU
    apply integral_eq_zero_of_ae
    filter_upwards [ae_L1_mem] with u hu
    rcases alloc_cases tie y u i with h | h
    · simp [h]
    · have hw := winner_of_alloc tie y u i (by rw [h]; norm_num)
      have h1 := Z_le_of_winner hn tie y u i hw
      rw [hyi0, zero_mul] at h1
      have h2 := Z_nonneg y u i hy (fun j => (hu j).1)
      have : highestOther y u i = 0 := le_antisymm h1 h2
      simp [this]
lemma alloc_nonneg (tie : TieRule n) (y u : Fin n → ℝ) (i : Fin n) : 0 ≤ alloc tie y u i := by
  rcases alloc_cases tie y u i with h | h <;> rw [h] <;> norm_num
lemma gV_nonneg (y : Fin n → ℝ) (i : Fin n) (u : Fin n → ℝ) (hu : 0 ≤ u i) : 0 ≤ gV y i u := by
  unfold gV; split_ifs
  · exact hu
  · exact le_refl _
lemma VU_mono_pos (hn : 2 ≤ n) (tie : TieRule n) (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n)
    (c c' : ℝ) (hc : 0 < c) (hcc : c ≤ c') :
    VU tie (Function.update y i c) i ≤ VU tie (Function.update y i c') i := by
  rw [VU_eq_int hn tie _ i (by simpa using hc), VU_eq_int hn tie _ i (by simpa using hc.trans_le hcc)]
  apply integral_mono_ae (integrable_gV _ i) (integrable_gV _ i)
  filter_upwards [ae_L1_mem] with u hu
  simp only [gV, Z_update_y, Function.update_self]
  split_ifs with h1 h2 h2
  · exact le_refl _
  · exfalso; apply h2; nlinarith [(hu i).1]
  · exact (hu i).1
  · exact le_refl _
lemma VU_mono_zero (hn : 2 ≤ n) (tie : TieRule n) (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n)
    (c' : ℝ) (hc : 0 < c') :
    VU tie (Function.update y i 0) i ≤ VU tie (Function.update y i c') i := by
  rw [VU_eq_int hn tie (Function.update y i c') i (by simpa using hc)]
  unfold VU
  have hy0 : ∀ j, 0 ≤ Function.update y i 0 j := by
    intro j; by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact hy j
  apply integral_mono_of_nonneg _ (integrable_gV _ i)
  · filter_upwards [ae_L1_mem] with u hu
    rcases alloc_cases tie (Function.update y i 0) u i with h | h
    · rw [h, zero_mul]; exact gV_nonneg _ i u (hu i).1
    · have hw := winner_of_alloc tie _ u i (by rw [h]; norm_num)
      have h1 := Z_le_of_winner hn tie _ u i hw
      simp only [Function.update_self, zero_mul] at h1
      have h2 := Z_nonneg _ u i hy0 (fun j => (hu j).1)
      have hZ : highestOther (Function.update y i 0) u i = 0 := le_antisymm h1 h2
      rw [Z_update_y] at hZ
      rw [h, one_mul]
      simp only [gV, Z_update_y, Function.update_self, hZ]
      split_ifs with h3
      · exact le_refl _
      · have : u i = 0 := by
          by_contra hne
          exact h3 (mul_pos hc (lt_of_le_of_ne (hu i).1 (Ne.symm hne)))
        rw [this]
  · filter_upwards [ae_L1_mem] with u hu
    exact mul_nonneg (alloc_nonneg _ _ _ _) (hu i).1
lemma VU_gap (hn : 2 ≤ n) (tie : TieRule n) (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n)
    (c c' : ℝ) (hc : 0 < c) (hcc : c ≤ c') :
    SU tie (Function.update y i c') i - SU tie (Function.update y i c) i ≤
      c' * (VU tie (Function.update y i c') i - VU tie (Function.update y i c) i) := by
  have hc' : 0 < c' := hc.trans_le hcc
  have hu1 : ∀ j, 0 ≤ Function.update y i c j := by
    intro j; by_cases hj : j = i
    · subst hj; simp [hc.le]
    · rw [Function.update_of_ne hj]; exact hy j
  have hu2 : ∀ j, 0 ≤ Function.update y i c' j := by
    intro j; by_cases hj : j = i
    · subst hj; simp [hc'.le]
    · rw [Function.update_of_ne hj]; exact hy j
  rw [SU_eq_int hn tie (Function.update y i c) i (by simpa using hc),
    SU_eq_int hn tie (Function.update y i c') i (by simpa using hc'),
    VU_eq_int hn tie (Function.update y i c) i (by simpa using hc),
    VU_eq_int hn tie (Function.update y i c') i (by simpa using hc'),
    ← integral_sub (integrable_gS _ hu2 i) (integrable_gS _ hu1 i),
    ← integral_sub (integrable_gV _ i) (integrable_gV _ i), ← integral_const_mul]
  apply integral_mono_ae ((integrable_gS _ hu2 i).sub (integrable_gS _ hu1 i))
    (((integrable_gV _ i).sub (integrable_gV _ i)).const_mul c')
  filter_upwards [ae_L1_mem] with u hu
  have hZ := Z_nonneg y u i hy (fun j => (hu j).1)
  have hui := (hu i).1
  simp only [Pi.sub_apply]
  unfold gS gV
  simp only [Z_update_y, Function.update_self]
  by_cases h2 : highestOther y u i < c * u i
  · have h1 : highestOther y u i < c' * u i := by nlinarith
    simp [h1, h2]
  · by_cases h1 : highestOther y u i < c' * u i
    · simp only [h1, h2, if_true, if_false, sub_zero]; nlinarith
    · simp [h1, h2]
lemma VU_zero_rival (hn : 2 ≤ n) (tie : TieRule n) (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n)
    (hyi : y i = 0) (k : Fin n) (hk : k ≠ i) (hyk : 0 < y k) : VU tie y i = 0 := by
  unfold VU
  apply integral_eq_zero_of_ae
  filter_upwards [ae_L1_mem, ae_L1_ne k 0] with u hu hk0
  rcases alloc_cases tie y u i with h | h
  · simp [h]
  · exfalso
    have hw := winner_of_alloc tie y u i (by rw [h]; norm_num)
    have h1 := Z_le_of_winner hn tie y u i hw
    rw [hyi, zero_mul] at h1
    have h2 := le_Z y u i k hk
    have : 0 < y k * u k := mul_pos hyk (lt_of_le_of_ne (hu k).1 (Ne.symm hk0))
    linarith
lemma VU_zero_all (tie : TieRule n) (y : Fin n → ℝ) (hy0 : ∀ j, y j = 0) (i : Fin n)
    (hi : tie.pick Finset.univ ≠ i) : VU tie y i = 0 := by
  unfold VU
  have : ∀ u, alloc tie y u i = 0 := by
    intro u
    unfold alloc winner
    have hS : (Finset.univ.filter fun j => ∀ k, y k * u k ≤ y j * u j) = Finset.univ := by
      ext j; simp [hy0]
    rw [hS, if_neg hi]
  simp [this]
lemma VU_pos (hn : 2 ≤ n) (tie : TieRule n) (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n)
    (hyi : 0 < y i) : 0 < VU tie y i := by
  rw [VU_eq_int hn tie y i hyi]
  set S := ∑ j, y j with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => hy j)
  set η := min 1 (y i / (2 * (S + 1))) with hηdef
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ y i / (2 * (S + 1)) := min_le_right _ _
  have hSη : S * η < y i / 2 := by
    have h1 : S * η ≤ S * (y i / (2 * (S + 1))) := mul_le_mul_of_nonneg_left hη2 hS0
    have h2 : S * (y i / (2 * (S + 1))) < y i / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  let a : Fin n → ℝ := fun j => if j = i then 1 / 2 else 0
  let b : Fin n → ℝ := fun j => if j = i then 1 else η
  set B : Set (Fin n → ℝ) := univ.pi (fun j => Ioo (a j) (b j)) with hBdef
  have hBm : MeasurableSet B := MeasurableSet.univ_pi (fun j => measurableSet_Ioo)
  have hB : 0 < L1 n B := by
    rw [hBdef, Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro j _
    have hab : a j < b j := by
      simp only [a, b]; split_ifs
      · norm_num
      · exact hη0
    rw [P_Ioo (a j) (b j) (by simp only [a]; split_ifs <;> norm_num) hab.le
      (by simp only [b]; split_ifs
          · exact le_refl _
          · exact hη1)]
    simpa using hab
  have hle : B.indicator (fun _ => (1 / 2 : ℝ)) ≤ᵐ[L1 n] gV y i := by
    filter_upwards [ae_L1_mem] with u hu
    by_cases huB : u ∈ B
    · rw [indicator_of_mem huB]
      have hmem : ∀ j, u j ∈ Ioo (a j) (b j) := by
        intro j; exact (mem_univ_pi.1 huB) j
      have hui : 1 / 2 < u i := by have := (hmem i).1; simpa [a] using this
      have hZ : highestOther y u i ≤ S * η := by
        apply Z_le y u i _ (mul_nonneg hS0 hη0.le)
        intro j hj
        have huj : u j < η := by have := (hmem j).2; simpa [b, hj] using this
        calc y j * u j ≤ y j * η := mul_le_mul_of_nonneg_left huj.le (hy j)
          _ ≤ S * η := mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun j _ => hy j) (Finset.mem_univ j)) hη0.le
      unfold gV
      rw [if_pos (by nlinarith)]
      linarith
    · rw [indicator_of_notMem huB]; exact gV_nonneg _ _ _ (hu i).1
  calc (0 : ℝ) < (L1 n).real B • (1 / 2 : ℝ) := by
        rw [smul_eq_mul]
        exact mul_pos (ENNReal.toReal_pos (ne_of_gt hB) (measure_ne_top _ _)) (by norm_num)
    _ = ∫ u, B.indicator (fun _ => (1 / 2 : ℝ)) u ∂(L1 n) := (integral_indicator_const _ hBm).symm
    _ ≤ ∫ u, gV y i u ∂(L1 n) :=
        integral_mono_ae ((integrable_const _).indicator hBm) (integrable_gV y i) hle
lemma scale_update (vbar α : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    (fun j => vbar j * Function.update α i u j) =
      Function.update (fun j => vbar j * α j) i (vbar i * u) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]
lemma nonneg_update (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n) (c : ℝ) (hc : 0 ≤ c) :
    ∀ j, 0 ≤ Function.update y i c j := by
  intro j; by_cases hj : j = i
  · subst hj; simp [hc]
  · rw [Function.update_of_ne hj]; exact hy j
lemma spend_upd (hn : 2 ≤ n) (vbar : Fin n → ℝ) (hv : ∀ j, 0 < vbar j) (tie : TieRule n)
    (α : Fin n → ℝ) (hα : ∀ j, 0 ≤ α j) (i : Fin n) (u : ℝ) (hu : 0 ≤ u) :
    spend vbar tie (Function.update α i u) i =
      endpointSpend (Function.update (fun j => vbar j * α j) i (vbar i * u)) i := by
  rw [spend_eq_SU vbar hv, scale_update, SU_eq_ES hn]
  exact nonneg_update _ (fun j => mul_nonneg (hv j).le (hα j)) i _ (mul_nonneg (hv i).le hu)
lemma loss_upd (vbar : Fin n → ℝ) (hv : ∀ j, 0 < vbar j) (tie : TieRule n)
    (α : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    loss vbar tie (Function.update α i u) i =
      - (vbar i * VU tie (Function.update (fun j => vbar j * α j) i (vbar i * u)) i) := by
  rw [loss_eq_VU vbar hv, scale_update]
lemma resp_facts (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ) (hv : ∀ j, 0 < vbar j) (hρ : ∀ j, 0 < ρ j)
    (tie : TieRule n) (α : Fin n → ℝ) (hα : ∀ j, α j ∈ Icc (0:ℝ) 1) (i : Fin n) :
    (response vbar ρ tie α i ∈ Icc (0:ℝ) 1 ∧
      spend vbar tie (Function.update α i (response vbar ρ tie α i)) i ≤ ρ i) ∧
    (∀ u, u ∈ Icc (0:ℝ) 1 → spend vbar tie (Function.update α i u) i ≤ ρ i →
      u ≤ response vbar ρ tie α i) ∧
    min 1 (4 * ρ i / vbar i) ≤ response vbar ρ tie α i := by
  set y : Fin n → ℝ := fun j => vbar j * α j with hydef
  have hy : ∀ j, 0 ≤ y j := fun j => mul_nonneg (hv j).le (hα j).1
  set G : ℝ → ℝ := fun u => endpointSpend (Function.update y i (vbar i * u)) i with hG
  set R : Set ℝ := {u | u ∈ Icc (0:ℝ) 1 ∧ spend vbar tie (Function.update α i u) i ≤ ρ i} with hR
  have hR' : R = Icc 0 1 ∩ G ⁻¹' Iic (ρ i) := by
    ext u
    simp only [hR, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Iic]
    constructor
    · rintro ⟨hu, hs⟩; refine ⟨hu, ?_⟩
      rw [spend_upd hn vbar hv tie α (fun j => (hα j).1) i u hu.1] at hs; exact hs
    · rintro ⟨hu, hs⟩; refine ⟨hu, ?_⟩
      rw [spend_upd hn vbar hv tie α (fun j => (hα j).1) i u hu.1]; exact hs
  have hGc : ContinuousOn G (Icc 0 1) := by
    apply (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (vbar i)) _).continuousOn
    intro u hu u' hu'
    rw [Real.coe_toNNReal _ (hv i).le, Real.dist_eq, Real.dist_eq]
    simp only [hG]
    rcases le_total u u' with h | h
    · have := ES_own_upper y hy i (vbar i * u) (vbar i * u')
        (mul_nonneg (hv i).le hu.1) (mul_le_mul_of_nonneg_left h (hv i).le)
      rw [abs_of_nonpos (by linarith : u - u' ≤ 0), abs_le]
      constructor <;> nlinarith [this.1, this.2]
    · have := ES_own_upper y hy i (vbar i * u') (vbar i * u)
        (mul_nonneg (hv i).le hu'.1) (mul_le_mul_of_nonneg_left h (hv i).le)
      rw [abs_of_nonneg (by linarith : 0 ≤ u - u'), abs_le]
      constructor <;> nlinarith [this.1, this.2]
  have hclosed : IsClosed R := by
    rw [hR']; exact hGc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hbdd : BddAbove R := ⟨1, fun u hu => hu.1.2⟩
  have hu0mem : min 1 (4 * ρ i / vbar i) ∈ R := by
    have hpos : 0 < min 1 (4 * ρ i / vbar i) := lt_min one_pos (by have := hρ i; have := hv i; positivity)
    refine ⟨⟨hpos.le, min_le_left _ _⟩, ?_⟩
    rw [spend_upd hn vbar hv tie α (fun j => (hα j).1) i _ hpos.le]
    have h1 := (ES_nonneg_le _ (nonneg_update y hy i _ (mul_nonneg (hv i).le hpos.le)) i).2
    simp only [Function.update_self] at h1
    have h2 : vbar i * min 1 (4 * ρ i / vbar i) ≤ 4 * ρ i := by
      calc vbar i * min 1 (4 * ρ i / vbar i) ≤ vbar i * (4 * ρ i / vbar i) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (hv i).le
        _ = 4 * ρ i := by have := (hv i).ne'; field_simp
    linarith
  have hne : R.Nonempty := ⟨_, hu0mem⟩
  have hresp : response vbar ρ tie α i = sSup R := rfl
  refine ⟨?_, fun u hu hs => ?_, ?_⟩
  · rw [hresp]; exact hclosed.csSup_mem hne hbdd
  · rw [hresp]; exact le_csSup hbdd ⟨hu, hs⟩
  · rw [hresp]; exact le_csSup hbdd hu0mem
lemma sppe_pos (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ) (hv : ∀ j, 0 < vbar j) (hρ : ∀ j, 0 < ρ j)
    (tie : TieRule n) (α : Fin n → ℝ) (hS : IsBayesianSPPE vbar ρ tie α) : ∀ j, 0 < α j := by
  have hα := hS.1
  set y : Fin n → ℝ := fun j => vbar j * α j with hydef
  have hy : ∀ j, 0 ≤ y j := fun j => mul_nonneg (hv j).le (hα j).1
  by_contra hneg
  push Not at hneg
  obtain ⟨j0, hj0⟩ := hneg
  have hj0' : α j0 = 0 := le_antisymm hj0 (hα j0).1
  obtain ⟨i, hαi, hVU⟩ : ∃ i, α i = 0 ∧ VU tie y i = 0 := by
    by_cases hpos : ∃ k, 0 < α k
    · obtain ⟨k, hk⟩ := hpos
      refine ⟨j0, hj0', VU_zero_rival hn tie y hy j0 (by simp [y, hj0']) k ?_ (mul_pos (hv k) hk)⟩
      intro hkj; rw [hkj, hj0'] at hk; exact lt_irrefl _ hk
    · push Not at hpos
      have hall : ∀ k, α k = 0 := fun k => le_antisymm (hpos k) (hα k).1
      obtain ⟨i, hi⟩ : ∃ i : Fin n, tie.pick Finset.univ ≠ i := by
        by_cases h0 : tie.pick Finset.univ = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, by omega⟩, h0⟩
      exact ⟨i, hall i, VU_zero_all tie y (fun k => by simp [y, hall k]) i hi⟩
  set a := min 1 (4 * ρ i / vbar i) with hadef
  have ha0 : 0 < a := lt_min one_pos (by have := hρ i; have := hv i; positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hfeas : spend vbar tie (Function.update α i a) i ≤ ρ i := by
    rw [spend_upd hn vbar hv tie α (fun j => (hα j).1) i a ha0.le]
    have h1 := (ES_nonneg_le _ (nonneg_update y hy i _ (mul_nonneg (hv i).le ha0.le)) i).2
    simp only [Function.update_self] at h1
    have h2 : vbar i * a ≤ 4 * ρ i := by
      calc vbar i * a ≤ vbar i * (4 * ρ i / vbar i) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (hv i).le
        _ = 4 * ρ i := by have := (hv i).ne'; field_simp
    linarith
  have hopt := (hS.2 i).2 a ⟨ha0.le, ha1⟩ hfeas
  rw [loss_eq_VU vbar hv, loss_upd vbar hv] at hopt
  have hpos := VU_pos hn tie (Function.update y i (vbar i * a))
    (nonneg_update y hy i _ (mul_nonneg (hv i).le ha0.le)) i (by simp; exact mul_pos (hv i) ha0)
  rw [hVU] at hopt
  have := hv i
  nlinarith
end AutobidSPPE.MO
namespace AutobidSPPE
open AutobidSPPE.MO
theorem section_2_2_core {n : ℕ} (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i)
    (tie : TieRule n) :
    (∀ α : Fin n → ℝ, (∀ i, α i ∈ Set.Icc (0 : ℝ) 1) → ∀ i,
      spend vbar tie α i = endpointSpend (fun j => vbar j * α j) i ∧
      endpointResponse vbar ρ (fun j => vbar j * α j) i = vbar i * response vbar ρ tie α i) ∧
    ∀ α : Fin n → ℝ, IsBayesianSPPE vbar ρ tie α ↔
      ((∀ i, α i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i, response vbar ρ tie α i = α i) := by
  refine ⟨fun α hα i => ⟨?_, ?_⟩, fun α => ⟨?_, ?_⟩⟩
  · rw [spend_eq_SU vbar hvbar, SU_eq_ES hn]
    exact fun j => mul_nonneg (hvbar j).le (hα j).1
  · set y : Fin n → ℝ := fun j => vbar j * α j with hydef
    unfold endpointResponse response
    have hset : {a | a ∈ Set.Icc (0 : ℝ) (vbar i) ∧ endpointSpend (Function.update y i a) i ≤ ρ i} =
        vbar i • {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ spend vbar tie (Function.update α i u) i ≤ ρ i} := by
      ext a
      rw [Set.mem_smul_set]
      constructor
      · rintro ⟨ha, hs⟩
        refine ⟨a / vbar i, ⟨⟨div_nonneg ha.1 (hvbar i).le, (div_le_one (hvbar i)).2 ha.2⟩, ?_⟩, ?_⟩
        · rw [spend_upd hn vbar hvbar tie α (fun j => (hα j).1) i _ (div_nonneg ha.1 (hvbar i).le)]
          have : vbar i * (a / vbar i) = a := by have := (hvbar i).ne'; field_simp
          rw [this]; exact hs
        · rw [smul_eq_mul]; have := (hvbar i).ne'; field_simp
      · rintro ⟨u, ⟨hu, hs⟩, rfl⟩
        rw [smul_eq_mul]
        refine ⟨⟨mul_nonneg (hvbar i).le hu.1, by nlinarith [hu.2, hvbar i]⟩, ?_⟩
        rw [spend_upd hn vbar hvbar tie α (fun j => (hα j).1) i _ hu.1] at hs
        exact hs
    rw [hset, Real.sSup_smul_of_nonneg (hvbar i).le, smul_eq_mul]
  · intro hS
    have hα := hS.1
    have hpos := sppe_pos hn vbar ρ hvbar hρ tie α hS
    refine ⟨hα, fun i => ?_⟩
    set y : Fin n → ℝ := fun j => vbar j * α j with hydef
    have hy : ∀ j, 0 ≤ y j := fun j => mul_nonneg (hvbar j).le (hα j).1
    have hyp : ∀ j, 0 < y j := fun j => mul_pos (hvbar j) (hpos j)
    obtain ⟨hrR, hle, -⟩ := resp_facts hn vbar ρ hvbar hρ tie α hα i
    set r := response vbar ρ tie α i with hrdef
    have h1 : α i ≤ r := hle _ (hα i) (by rw [Function.update_eq_self]; exact (hS.2 i).1)
    by_contra hne
    have hlt : α i < r := lt_of_le_of_ne h1 (Ne.symm hne)
    have hopt := (hS.2 i).2 r hrR.1 hrR.2
    rw [loss_eq_VU vbar hvbar, loss_upd vbar hvbar] at hopt
    have hyc : Function.update y i (vbar i * α i) = y := Function.update_eq_self i y
    set c := vbar i * α i with hcdef
    set c' := vbar i * r with hc'def
    have hc : 0 < c := mul_pos (hvbar i) (hpos i)
    have hcc : c < c' := mul_lt_mul_of_pos_left hlt (hvbar i)
    have hgap := VU_gap hn tie y hy i c c' hc hcc.le
    rw [SU_eq_ES hn tie _ (nonneg_update y hy i _ (hc.trans hcc).le),
      SU_eq_ES hn tie _ (nonneg_update y hy i _ hc.le)] at hgap
    try rw [hyc] at hgap
    have hlow := ES_own_lower y hy i c c' hc hcc.le
    try rw [hyc] at hlow
    have hES := ES_pos hn y hyp i
    have hsq : 0 < (c' - c) * endpointSpend y i ^ 2 := mul_pos (by linarith) (pow_pos hES 2)
    have hdiff : 0 < endpointSpend (Function.update y i c') i - endpointSpend y i := by
      by_contra hcon; push Not at hcon
      have : c * c' * (endpointSpend (Function.update y i c') i - endpointSpend y i) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos hc (hc.trans hcc)).le hcon
      linarith
    try rw [hyc] at hgap
    have hVUgap : 0 < VU tie (Function.update y i c') i - VU tie y i := by
      by_contra hcon; push Not at hcon
      have : c' * (VU tie (Function.update y i c') i - VU tie y i) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hc.trans hcc).le hcon
      linarith
    have := hvbar i
    nlinarith
  · rintro ⟨hα, hfix⟩
    refine ⟨hα, fun i => ⟨?_, ?_⟩⟩
    · obtain ⟨hrR, -, -⟩ := resp_facts hn vbar ρ hvbar hρ tie α hα i
      have := hrR.2
      rwa [hfix i, Function.update_eq_self] at this
    · intro a ha hfa
      obtain ⟨-, hle, hu0⟩ := resp_facts hn vbar ρ hvbar hρ tie α hα i
      rw [hfix i] at hle hu0
      have hai : a ≤ α i := hle a ha hfa
      have hαpos : 0 < α i :=
        lt_of_lt_of_le (lt_min one_pos (by have := hρ i; have := hvbar i; positivity)) hu0
      set y : Fin n → ℝ := fun j => vbar j * α j with hydef
      have hy : ∀ j, 0 ≤ y j := fun j => mul_nonneg (hvbar j).le (hα j).1
      have hyc : Function.update y i (vbar i * α i) = y := Function.update_eq_self i y
      rw [loss_eq_VU vbar hvbar, loss_upd vbar hvbar]
      have hmono : VU tie (Function.update y i (vbar i * a)) i ≤
          VU tie (Function.update y i (vbar i * α i)) i := by
        rcases ha.1.eq_or_lt with h0 | hapos
        · rw [← h0, mul_zero]
          exact VU_mono_zero hn tie y hy i _ (mul_pos (hvbar i) hαpos)
        · exact VU_mono_pos hn tie y hy i _ _ (mul_pos (hvbar i) hapos)
            (mul_le_mul_of_nonneg_left hai (hvbar i).le)
      rw [hyc] at hmono
      have := hvbar i
      nlinarith
end AutobidSPPE
end


