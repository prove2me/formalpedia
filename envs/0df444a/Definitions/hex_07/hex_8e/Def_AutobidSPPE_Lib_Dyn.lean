-- Prove2me | Definitions.hex_07.hex_8e.Def_AutobidSPPE_Lib_Dyn
-- name    : AutobidSPPE_Lib_Dyn
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T07:20:28.50545+00:00
-- url     : https://prove2.me/theorems/078ea384-36b5-542b-8d1f-238be8576c2c
-- title:
--   Autobidding SPPE library: triangular-error contraction and convergence theorems
-- statement:
--   Supporting library (Chen–Morgenstern–Yang, §2.8–2.9): the convergence analysis.
--
--   1. Lemma 2.16: $\|y_{<i}-p^{[i-1]}(y_i,y_{>i})\|_\infty\le C_{\mathrm{tri}}\max_{k<i}|e_k(y)|$ and $\|y-y^*\|_\infty\le C_{\mathrm{tri}}\max_i|e_i(y)|\le C_{\mathrm{tri}}W^{n-1}E(y)$.
--   2. Lemma 2.17: the weighted triangular error contracts, $E(y^+)\le\theta E(y)$.
--   3. Lemma 2.18: the potential satisfies $0\le\mathcal V\le1$, $\mathcal V(\alpha^+)\le\theta^2\mathcal V(\alpha)$ and $\|\mathcal R(\alpha)\|_\infty^2\le Q_{\mathrm{res}}^2\mathcal V(\alpha)$.
--   4. Lemma 2.20: $\|\alpha-\alpha^*\|_\infty\le P_{\mathrm{err}}\sqrt{\mathcal V(\alpha)}$.
--   5. Theorems 2.19 and 2.21 and the goal Theorem 2.2: existence and uniqueness of the Bayesian SPPE, the best-iterate bound $\min_{t<N}\|\mathcal R(\alpha^{(t)})\|_\infty^2\le C_{\mathrm{res}}/N$, convergence, and the last-iterate bounds $\|\alpha^{(T_0+k)}-\alpha^*\|_\infty\le P_{\mathrm{err}}\theta^k$, $\|\mathcal R(\alpha^{(T_0+k)})\|_\infty\le Q_{\mathrm{res}}\theta^k$.
-- source:
--   Chen–Morgenstern–Yang, Convergent Dynamics in Second Price Autobidding Games, STOC 2027 submission #758, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/758.pdf, §2 (pp. 7–24)

import Mathlib
import Definitions.hex_02.hex_49.Def_AutobidSPPE_weightedError
import Definitions.hex_89.hex_88.Def_AutobidSPPE_endpointResidual
import Definitions.hex_95.hex_5d.Def_AutobidSPPE_StepCondition
import Definitions.hex_cb.hex_36.Def_AutobidSPPE_theta
import Definitions.hex_bb.hex_07.Def_AutobidSPPE_Lib_Ind
import Definitions.hex_62.hex_46.Def_AutobidSPPE_Lib_RespModel
import Definitions.hex_04.hex_25.Def_AutobidSPPE_Lib_ConstES
import Definitions.hex_e4.hex_08.Def_AutobidSPPE_potential
import Definitions.hex_13.hex_bd.Def_AutobidSPPE_residual
import Definitions.hex_80.hex_20.Def_AutobidSPPE_iterate
import Definitions.hex_96.hex_1c.Def_AutobidSPPE_Cres
import Definitions.hex_03.hex_c8.Def_AutobidSPPE_Perr
import Definitions.hex_9c.hex_e1.Def_AutobidSPPE_Qres
import Definitions.hex_7b.hex_ac.Def_AutobidSPPE_T0
section
namespace AutobidSPPE
namespace FD1
lemma vhat_pos {n : ℕ} {vbar vhat : Fin n → ℝ} (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) :
    ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
lemma target_lip {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i) (k : Fin n)
    (y y' : Fin n → ℝ) (hy : y ∈ endpointBox vbar ρ) (hy' : y' ∈ endpointBox vbar ρ)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ j : Fin n, k < j → |y j - y' j| ≤ B) :
    |target vbar ρ k y - target vbar ρ k y'| ≤ Lp vhat ρ * B := by
  have hk1 : k.val + 1 ≤ n := k.isLt
  obtain ⟨hz, hzy⟩ := condEq_spec hn vbar vhat ρ hvbar hρ (k.val + 1) hk1 y hy
  obtain ⟨hz', hzy'⟩ := condEq_spec hn vbar vhat ρ hvbar hρ (k.val + 1) hk1 y' hy'
  have hLp := (Lp_spec (by omega) vhat ρ (vhat_pos hvbar) hρ).1
  unfold target
  rcases lt_or_eq_of_le hk1 with hlt | heq
  · have hl := condEq_lip hn vbar vhat ρ hvbar hρ (k.val + 1) hlt _ _ hz hz'
    calc |condEq vbar ρ (k.val + 1) y k - condEq vbar ρ (k.val + 1) y' k|
        ≤ ‖fun j : {j : Fin n // j.val < k.val + 1} =>
            condEq vbar ρ (k.val + 1) y j - condEq vbar ρ (k.val + 1) y' j‖ := by
          have := norm_le_pi_norm (fun j : {j : Fin n // j.val < k.val + 1} =>
            condEq vbar ρ (k.val + 1) y j - condEq vbar ρ (k.val + 1) y' j) ⟨k, by omega⟩
          simpa [Real.norm_eq_abs] using this
      _ ≤ Lp vhat ρ * ‖fun j : {j : Fin n // k.val + 1 ≤ j.val} =>
            condEq vbar ρ (k.val + 1) y j - condEq vbar ρ (k.val + 1) y' j‖ := hl
      _ ≤ Lp vhat ρ * B := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply (pi_norm_le_iff_of_nonneg hB0).2
          intro j
          rw [Real.norm_eq_abs, hzy j.1 j.2, hzy' j.1 j.2]
          exact hB j.1 (Fin.lt_def.2 (by have := j.2; omega))
  · have h1 : condEq vbar ρ (k.val + 1) y = condEq vbar ρ (k.val + 1) y' :=
      condEq_eq hn vbar vhat ρ hvbar hρ (k.val + 1) hk1 y _ hz'
        (fun j hj => by have := j.isLt; omega)
    rw [h1, sub_self, abs_zero]
    exact mul_nonneg (by linarith) hB0
lemma prefix_bound {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (i : ℕ) (hi : i ≤ n) (y : Fin n → ℝ) (hy : y ∈ endpointBox vbar ρ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ k : Fin n, k.val < i → |condError vbar ρ k y| ≤ M) :
    ∀ k : Fin n, k.val < i → |y k - condEq vbar ρ i y k| ≤ Ctri vhat ρ * M := by
  obtain ⟨hz, hzy⟩ := condEq_spec hn vbar vhat ρ hvbar hρ i hi y hy
  have hLp := (Lp_spec (by omega) vhat ρ (vhat_pos hvbar) hρ).1
  have hC := (Ctri_spec (by omega) vhat ρ (vhat_pos hvbar) hρ).2.2.2
  set z := condEq vbar ρ i y with hzdef
  have hzt : ∀ k : Fin n, k.val < i → target vbar ρ k z = z k := by
    intro k hk
    unfold target
    have hz1 : IsCondEq vbar ρ (k.val + 1) z := ⟨hz.1, fun j hj => hz.2 j (by omega)⟩
    rw [condEq_eq hn vbar vhat ρ hvbar hρ (k.val + 1) (by omega) z z hz1 (fun _ _ => rfl)]
  have key : ∀ m : ℕ, ∀ k : Fin n, k.val < i → i - 1 - k.val < m →
      |y k - z k| ≤ (1 + Lp vhat ρ) ^ m * M := by
    intro m
    induction m with
    | zero => intro k _ h; omega
    | succ m ih =>
      intro k hk hm
      have hpow : 1 ≤ (1 + Lp vhat ρ) ^ m := one_le_pow₀ (by linarith)
      have hB0 : 0 ≤ (1 + Lp vhat ρ) ^ m * M := mul_nonneg (by linarith) hM0
      have hB : ∀ j : Fin n, k < j → |y j - z j| ≤ (1 + Lp vhat ρ) ^ m * M := by
        intro j hj
        have hj' := Fin.lt_def.1 hj
        by_cases hji : j.val < i
        · exact ih j hji (by omega)
        · rw [hzy j (by omega), sub_self, abs_zero]; exact hB0
      have ht := target_lip hn vbar vhat ρ hvbar hρ k y z hy hz.1 _ hB0 hB
      have he := hM k hk
      unfold condError at he
      rw [hzt k hk] at ht
      calc |y k - z k| = |(y k - target vbar ρ k y) + (target vbar ρ k y - z k)| := by ring_nf
        _ ≤ |y k - target vbar ρ k y| + |target vbar ρ k y - z k| := abs_add_le _ _
        _ ≤ M + Lp vhat ρ * ((1 + Lp vhat ρ) ^ m * M) := add_le_add he ht
        _ ≤ (1 + Lp vhat ρ) ^ (m + 1) * M := by
          rw [pow_succ]
          nlinarith [mul_le_mul_of_nonneg_right hpow hM0]
  intro k hk
  rw [hC]
  exact key n k hk (by omega)
end FD1
open FD1 in
theorem lemma_2_16_core {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i) :
    (∀ y ∈ endpointBox vbar ρ, ∀ i : Fin n,
      ‖fun j : {j : Fin n // j < i} => y j - condEq vbar ρ i.val y j‖ ≤
        Ctri vhat ρ * ⨆ k : {k : Fin n // k < i}, |condError vbar ρ k.1 y|) ∧
    (∀ y ∈ endpointBox vbar ρ, ∀ ystar : Fin n → ℝ, IsCondEq vbar ρ n ystar →
      ‖y - ystar‖ ≤ Ctri vhat ρ * ⨆ i, |condError vbar ρ i y| ∧
      Ctri vhat ρ * ⨆ i, |condError vbar ρ i y| ≤
        Ctri vhat ρ * W vhat ρ ^ (n - 1) * weightedError vbar vhat ρ y) := by
  have hC1 := (Ctri_spec (by omega) vhat ρ (vhat_pos hvbar) hρ).1
  have hW2 := (W_spec (by omega) vhat ρ (vhat_pos hvbar) hρ).1
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun y hy i => ?_, fun y hy ystar hstar => ?_⟩
  · have hM0 : 0 ≤ ⨆ k : {k : Fin n // k < i}, |condError vbar ρ k.1 y| :=
      Real.iSup_nonneg (fun _ => abs_nonneg _)
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) hM0)).2
    intro j
    rw [Real.norm_eq_abs]
    refine prefix_bound hn vbar vhat ρ hvbar hρ i.val i.isLt.le y hy _ hM0 ?_ j.1
      (Fin.lt_def.1 j.2)
    intro k hk
    exact le_ciSup (f := fun k : {k : Fin n // k < i} => |condError vbar ρ k.1 y|)
      (Finite.bddAbove_range _) ⟨k, Fin.lt_def.2 hk⟩
  · have hM0 : 0 ≤ ⨆ i, |condError vbar ρ i y| := Real.iSup_nonneg (fun _ => abs_nonneg _)
    have heq : condEq vbar ρ n y = ystar :=
      condEq_eq hn vbar vhat ρ hvbar hρ n le_rfl y ystar hstar (fun j hj => by have := j.isLt; omega)
    refine ⟨?_, ?_⟩
    · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) hM0)).2
      intro j
      rw [Real.norm_eq_abs, Pi.sub_apply, ← heq]
      exact prefix_bound hn vbar vhat ρ hvbar hρ n le_rfl y hy _ hM0
        (fun k _ => le_ciSup (f := fun i => |condError vbar ρ i y|) (Finite.bddAbove_range _) k) j j.isLt
    · rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply ciSup_le
      intro i
      have hWpos : 0 < W vhat ρ := by linarith
      have hp : 0 < W vhat ρ ^ i.val := pow_pos hWpos _
      have h1 : |condError vbar ρ i y| / W vhat ρ ^ i.val ≤ weightedError vbar vhat ρ y :=
        le_ciSup (f := fun i : Fin n => |condError vbar ρ i y| / W vhat ρ ^ i.val)
          (Finite.bddAbove_range _) i
      have h2 : W vhat ρ ^ i.val ≤ W vhat ρ ^ (n - 1) :=
        pow_le_pow_right₀ (by linarith) (by have := i.isLt; omega)
      have h3 : 0 ≤ weightedError vbar vhat ρ y := le_trans (div_nonneg (abs_nonneg _) hp.le) h1
      rw [div_le_iff₀ hp] at h1
      nlinarith
namespace FD1
lemma sector_q {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (y : Fin n → ℝ) (hy : y ∈ endpointBox vbar ρ) (i : Fin n) :
    ∃ c, gammaLow vhat ρ ≤ c ∧ c ≤ b0 vhat ρ ∧
      y i - endpointResponse vbar ρ (condEq vbar ρ i.val y) i = c * condError vbar ρ i y := by
  obtain ⟨hzt, hzty⟩ := condEq_spec hn vbar vhat ρ hvbar hρ i.val (by omega) y hy
  obtain ⟨hzh, hzhy⟩ := condEq_spec hn vbar vhat ρ hvbar hρ (i.val + 1) i.isLt y hy
  have hagree : ∀ j : Fin n, i < j → condEq vbar ρ i.val y j = condEq vbar ρ (i.val + 1) y j :=
    fun j hj => by
      have := Fin.lt_def.1 hj
      rw [hzty j (by omega), hzhy j (by omega)]
  have hS := lemma_2_15_core hn vbar vhat ρ hvbar hρ i (condEq vbar ρ (i.val + 1) y) hzh
    (condEq vbar ρ i.val y) hzt hagree
  have hti : condEq vbar ρ i.val y i = y i := hzty i le_rfl
  have hce : condError vbar ρ i y = condEq vbar ρ i.val y i - condEq vbar ρ (i.val + 1) y i := by
    unfold condError target; rw [hti]
  have hγ1 := (gammaLow_spec (by omega) vhat ρ (vhat_pos hvbar) hρ).2.2.1
  have hb := (b0_spec (by omega) vhat ρ (vhat_pos hvbar) hρ).1
  by_cases h : condEq vbar ρ i.val y i = condEq vbar ρ (i.val + 1) y i
  · refine ⟨gammaLow vhat ρ, le_rfl, by linarith, ?_⟩
    have := hS.1 h
    rw [hce, h, sub_self, mul_zero]
    rw [hti] at this; exact this
  · obtain ⟨h1, h2⟩ := hS.2 h
    have hne : condEq vbar ρ i.val y i - condEq vbar ρ (i.val + 1) y i ≠ 0 := sub_ne_zero.2 h
    refine ⟨_, h1, h2, ?_⟩
    rw [hce, div_mul_cancel₀ _ hne, hti]
lemma G_q_bound {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (y : Fin n → ℝ) (hy : y ∈ endpointBox vbar ρ) (j : Fin n) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ k : Fin n, k.val < j.val → |condError vbar ρ k y| ≤ M) :
    |endpointResidual vbar ρ y j - (y j - endpointResponse vbar ρ (condEq vbar ρ j.val y) j)| ≤
      Dtri vhat ρ * M := by
  obtain ⟨hzt, hzty⟩ := condEq_spec hn vbar vhat ρ hvbar hρ j.val (by omega) y hy
  obtain ⟨hC1, -, hD, -⟩ := Ctri_spec (by omega) vhat ρ (vhat_pos hvbar) hρ
  have hLr := (Lr_spec (by omega) vhat ρ (vhat_pos hvbar) hρ).1
  have hl := EB_lip_box hn vbar vhat ρ hvbar hρ y _ hy hzt.1 j
  have hn2 : ‖y - condEq vbar ρ j.val y‖ ≤ Ctri vhat ρ * M := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) hM0)).2
    intro k
    rw [Real.norm_eq_abs, Pi.sub_apply]
    by_cases hk : k.val < j.val
    · exact prefix_bound hn vbar vhat ρ hvbar hρ j.val (by omega) y hy M hM0 hM k hk
    · rw [hzty k (by omega), sub_self, abs_zero]; exact mul_nonneg (by linarith) hM0
  unfold endpointResidual
  rw [hD]
  calc |y j - endpointResponse vbar ρ y j - (y j - endpointResponse vbar ρ (condEq vbar ρ j.val y) j)|
      = |endpointResponse vbar ρ y j - endpointResponse vbar ρ (condEq vbar ρ j.val y) j| := by
        rw [← abs_neg]; ring_nf
    _ ≤ Lr vhat ρ * ‖y - condEq vbar ρ j.val y‖ := hl
    _ ≤ Lr vhat ρ * (Ctri vhat ρ * M) := mul_le_mul_of_nonneg_left hn2 (by linarith)
    _ = Lr vhat ρ * Ctri vhat ρ * M := by ring
lemma step_bound {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (τ : Fin n → ℝ) (hτ : StepCondition vhat ρ τ)
    (y : Fin n → ℝ) (hy : y ∈ endpointBox vbar ρ) (i : Fin n) :
    |condError vbar ρ i (fun i => y i - τ i * endpointResidual vbar ρ y i)| ≤
      (1 - gammaLow vhat ρ * τ i / 2) * (W vhat ρ ^ i.val * weightedError vbar vhat ρ y) := by
  have hn1 : 1 ≤ n := by omega
  have hv := vhat_pos hvbar
  obtain ⟨hτpos, hτsep, -, -⟩ := step_spec hn1 vhat ρ τ hv hρ hτ
  obtain ⟨hγ0, -, hγ1, -, -⟩ := gammaLow_spec hn1 vhat ρ hv hρ
  obtain ⟨hLp2, -⟩ := Lp_spec hn1 vhat ρ hv hρ
  obtain ⟨hb1, -⟩ := b0_spec hn1 vhat ρ hv hρ
  obtain ⟨-, hD1, -, -⟩ := Ctri_spec hn1 vhat ρ hv hρ
  obtain ⟨hW2, hW4⟩ := W_spec hn1 vhat ρ hv hρ
  obtain ⟨hε0, hε12, hεle⟩ := eps_spec hn1 vhat ρ hv hρ
  obtain ⟨hδ0, -, hδW⟩ := delta_spec hn1 vhat ρ hv hρ
  have hWpos : 0 < W vhat ρ := by linarith
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hEk : ∀ k : Fin n, |condError vbar ρ k y| ≤ W vhat ρ ^ k.val * weightedError vbar vhat ρ y := by
    intro k
    have h1 : |condError vbar ρ k y| / W vhat ρ ^ k.val ≤ weightedError vbar vhat ρ y :=
      le_ciSup (f := fun i : Fin n => |condError vbar ρ i y| / W vhat ρ ^ i.val)
        (Finite.bddAbove_range _) k
    rw [div_le_iff₀ (pow_pos hWpos _)] at h1; linarith
  have hE0 : 0 ≤ weightedError vbar vhat ρ y :=
    le_trans (div_nonneg (abs_nonneg _) (pow_pos hWpos _).le)
      (le_ciSup (f := fun i : Fin n => |condError vbar ρ i y| / W vhat ρ ^ i.val)
        (Finite.bddAbove_range _) ⟨0, by omega⟩)
  set E := weightedError vbar vhat ρ y with hEdef
  set yp : Fin n → ℝ := fun i => y i - τ i * endpointResidual vbar ρ y i with hypdef
  have hyp_box : yp ∈ endpointBox vbar ρ := by
    have := box_invariant vbar ρ (fun i => (hvbar i).1) hρ τ
      (fun i => ⟨(hτpos i).1, by have := (hτpos i).2.2; linarith⟩) y hy
    convert this using 1
    funext k; simp only [yp, endpointResidual]; ring
  have hGq : ∀ j : Fin n, |endpointResidual vbar ρ y j -
      (y j - endpointResponse vbar ρ (condEq vbar ρ j.val y) j)| ≤
      gammaLow vhat ρ / 4 * (W vhat ρ ^ j.val * E) := by
    intro j
    have hX0 : 0 ≤ W vhat ρ ^ j.val * E := mul_nonneg (pow_pos hWpos _).le hE0
    have h := G_q_bound hn vbar vhat ρ hvbar hρ y hy j (W vhat ρ ^ j.val * E / W vhat ρ)
      (div_nonneg hX0 hWpos.le) (by
        intro k hk
        rw [le_div_iff₀ hWpos]
        have hp : W vhat ρ ^ k.val * W vhat ρ ≤ W vhat ρ ^ j.val := by
          rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by omega)
        nlinarith [hEk k, mul_le_mul_of_nonneg_right hp hE0])
    have hDW : Dtri vhat ρ ≤ gammaLow vhat ρ / 4 * W vhat ρ := by
      rw [div_le_iff₀ hγ0] at hW4; linarith
    calc _ ≤ Dtri vhat ρ * (W vhat ρ ^ j.val * E / W vhat ρ) := h
      _ = Dtri vhat ρ / W vhat ρ * (W vhat ρ ^ j.val * E) := by ring
      _ ≤ gammaLow vhat ρ / 4 * (W vhat ρ ^ j.val * E) := by
          apply mul_le_mul_of_nonneg_right _ hX0
          rw [div_le_iff₀ hWpos]; linarith
  have hG : ∀ j : Fin n, |endpointResidual vbar ρ y j| ≤
      (b0 vhat ρ + Dtri vhat ρ) * (W vhat ρ ^ j.val * E) := by
    intro j
    obtain ⟨c, hc1, hc2, hc⟩ := sector_q hn vbar vhat ρ hvbar hρ y hy j
    have hX0 : 0 ≤ W vhat ρ ^ j.val * E := mul_nonneg (pow_pos hWpos _).le hE0
    have hq : |y j - endpointResponse vbar ρ (condEq vbar ρ j.val y) j| ≤
        b0 vhat ρ * (W vhat ρ ^ j.val * E) := by
      rw [hc, abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul hc2 (hEk j) (abs_nonneg _) (by linarith)
    have h2 := hGq j
    have h3 : gammaLow vhat ρ / 4 * (W vhat ρ ^ j.val * E) ≤ Dtri vhat ρ * (W vhat ρ ^ j.val * E) :=
      mul_le_mul_of_nonneg_right (by linarith) hX0
    calc |endpointResidual vbar ρ y j|
        ≤ |y j - endpointResponse vbar ρ (condEq vbar ρ j.val y) j| +
          |endpointResidual vbar ρ y j - (y j - endpointResponse vbar ρ (condEq vbar ρ j.val y) j)| := by
          have := abs_add_le (y j - endpointResponse vbar ρ (condEq vbar ρ j.val y) j)
            (endpointResidual vbar ρ y j - (y j - endpointResponse vbar ρ (condEq vbar ρ j.val y) j))
          simpa using this
      _ ≤ _ := by linarith
  set B := eps vhat ρ * τ i * (b0 vhat ρ + Dtri vhat ρ) * (W vhat ρ ^ i.val * E) with hBdef
  have hB0 : 0 ≤ B := by
    have := (hτpos i).1
    have : 0 ≤ W vhat ρ ^ i.val * E := mul_nonneg (pow_pos hWpos _).le hE0
    positivity
  have hmove : ∀ j : Fin n, i < j → |y j - yp j| ≤ B := by
    intro j hij
    have hij' := Fin.lt_def.1 hij
    set m := j.val - i.val with hm
    have hm1 : m ≠ 0 := by omega
    have key : delta vhat ρ ^ m * W vhat ρ ^ j.val = eps vhat ρ ^ m * W vhat ρ ^ i.val := by
      have : j.val = m + i.val := by omega
      rw [this, pow_add, ← mul_assoc, ← mul_pow, hδW]
    have hεm : eps vhat ρ ^ m ≤ eps vhat ρ := pow_le_of_le_one hε0.le (by linarith) hm1
    have hsep := hτsep i j hij.le
    have hτj := (hτpos j).1
    have hτi := (hτpos i).1
    have hX0 : 0 ≤ W vhat ρ ^ j.val * E := mul_nonneg (pow_pos hWpos _).le hE0
    have hbD : 0 ≤ b0 vhat ρ + Dtri vhat ρ := by linarith
    calc |y j - yp j| = τ j * |endpointResidual vbar ρ y j| := by
          simp only [yp]; rw [sub_sub_cancel, abs_mul, abs_of_pos hτj]
      _ ≤ τ j * ((b0 vhat ρ + Dtri vhat ρ) * (W vhat ρ ^ j.val * E)) :=
          mul_le_mul_of_nonneg_left (hG j) hτj.le
      _ ≤ (delta vhat ρ ^ m * τ i) * ((b0 vhat ρ + Dtri vhat ρ) * (W vhat ρ ^ j.val * E)) :=
          mul_le_mul_of_nonneg_right hsep (mul_nonneg hbD hX0)
      _ = τ i * (b0 vhat ρ + Dtri vhat ρ) * E * (delta vhat ρ ^ m * W vhat ρ ^ j.val) := by ring
      _ = τ i * (b0 vhat ρ + Dtri vhat ρ) * E * (eps vhat ρ ^ m * W vhat ρ ^ i.val) := by rw [key]
      _ ≤ τ i * (b0 vhat ρ + Dtri vhat ρ) * E * (eps vhat ρ * W vhat ρ ^ i.val) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hεm (pow_pos hWpos _).le
      _ = B := by rw [hBdef]; ring
  have htgt := target_lip hn vbar vhat ρ hvbar hρ i y yp hy hyp_box B hB0 hmove
  have hLB : Lp vhat ρ * B ≤ gammaLow vhat ρ / 4 * τ i * (W vhat ρ ^ i.val * E) := by
    have hpos : 0 < 4 * Lp vhat ρ * (b0 vhat ρ + Dtri vhat ρ) := by
      have : 0 < b0 vhat ρ + Dtri vhat ρ := by linarith
      positivity
    rw [le_div_iff₀ hpos] at hεle
    have hX0 : 0 ≤ τ i * (W vhat ρ ^ i.val * E) :=
      mul_nonneg (hτpos i).1.le (mul_nonneg (pow_pos hWpos _).le hE0)
    calc Lp vhat ρ * B = (eps vhat ρ * (4 * Lp vhat ρ * (b0 vhat ρ + Dtri vhat ρ))) / 4 *
          (τ i * (W vhat ρ ^ i.val * E)) := by rw [hBdef]; ring
      _ ≤ gammaLow vhat ρ / 4 * (τ i * (W vhat ρ ^ i.val * E)) := by
          apply mul_le_mul_of_nonneg_right _ hX0; linarith
      _ = _ := by ring
  obtain ⟨c, hc1, hc2, hc⟩ := sector_q hn vbar vhat ρ hvbar hρ y hy i
  have hτi := (hτpos i).1
  have hτb : τ i * b0 vhat ρ ≤ 1 := by
    have := (hτpos i).2.1; rw [le_div_iff₀ (by linarith)] at this; linarith
  have hX0 : 0 ≤ W vhat ρ ^ i.val * E := mul_nonneg (pow_pos hWpos _).le hE0
  have hown : |condError vbar ρ i y - τ i * (y i - endpointResponse vbar ρ (condEq vbar ρ i.val y) i)|
      ≤ (1 - gammaLow vhat ρ * τ i) * (W vhat ρ ^ i.val * E) := by
    rw [hc]
    have h1 : 0 ≤ 1 - τ i * c := by nlinarith
    rw [show condError vbar ρ i y - τ i * (c * condError vbar ρ i y) =
      (1 - τ i * c) * condError vbar ρ i y by ring, abs_mul, abs_of_nonneg h1]
    calc (1 - τ i * c) * |condError vbar ρ i y| ≤ (1 - gammaLow vhat ρ * τ i) * |condError vbar ρ i y| :=
          mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hEk i) (by nlinarith)
  have hmid : |τ i * (endpointResidual vbar ρ y i -
      (y i - endpointResponse vbar ρ (condEq vbar ρ i.val y) i))| ≤
      gammaLow vhat ρ / 4 * τ i * (W vhat ρ ^ i.val * E) := by
    rw [abs_mul, abs_of_pos hτi]
    calc τ i * _ ≤ τ i * (gammaLow vhat ρ / 4 * (W vhat ρ ^ i.val * E)) :=
          mul_le_mul_of_nonneg_left (hGq i) hτi.le
      _ = _ := by ring
  have hdec : condError vbar ρ i yp =
      (condError vbar ρ i y - τ i * (y i - endpointResponse vbar ρ (condEq vbar ρ i.val y) i)) -
      τ i * (endpointResidual vbar ρ y i - (y i - endpointResponse vbar ρ (condEq vbar ρ i.val y) i)) +
      (target vbar ρ i y - target vbar ρ i yp) := by
    simp only [condError, yp]; ring
  rw [hdec]
  have t1 := abs_add_le
    (condError vbar ρ i y - τ i * (y i - endpointResponse vbar ρ (condEq vbar ρ i.val y) i) -
      τ i * (endpointResidual vbar ρ y i - (y i - endpointResponse vbar ρ (condEq vbar ρ i.val y) i)))
    (target vbar ρ i y - target vbar ρ i yp)
  have t2 := abs_sub
    (condError vbar ρ i y - τ i * (y i - endpointResponse vbar ρ (condEq vbar ρ i.val y) i))
    (τ i * (endpointResidual vbar ρ y i - (y i - endpointResponse vbar ρ (condEq vbar ρ i.val y) i)))
  nlinarith
end FD1
open FD1 in
theorem lemma_2_17_core {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i)
    (τ : Fin n → ℝ) (hτ : StepCondition vhat ρ τ) :
    0 < theta vhat ρ τ ∧ theta vhat ρ τ < 1 ∧
    ∀ y ∈ endpointBox vbar ρ,
      weightedError vbar vhat ρ (fun i => y i - τ i * endpointResidual vbar ρ y i) ≤
        theta vhat ρ τ * weightedError vbar vhat ρ y := by
  have hn1 : 1 ≤ n := by omega
  have hv := vhat_pos hvbar
  obtain ⟨hθ0, hθ1, hθγ, -⟩ := theta_spec hn1 vhat ρ τ hv hρ hτ
  refine ⟨hθ0, hθ1, fun y hy => ?_⟩
  have hW2 := (W_spec hn1 vhat ρ hv hρ).1
  have hWpos : 0 < W vhat ρ := by linarith
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hE0 : 0 ≤ weightedError vbar vhat ρ y :=
    le_trans (div_nonneg (abs_nonneg _) (pow_pos hWpos _).le)
      (le_ciSup (f := fun i : Fin n => |condError vbar ρ i y| / W vhat ρ ^ i.val)
        (Finite.bddAbove_range _) ⟨0, by omega⟩)
  unfold weightedError
  apply ciSup_le
  intro i
  have h := step_bound hn vbar vhat ρ hvbar hρ τ hτ y hy i
  have hp := pow_pos hWpos i.val
  rw [div_le_iff₀ hp]
  have hX0 : 0 ≤ W vhat ρ ^ i.val * weightedError vbar vhat ρ y := mul_nonneg hp.le hE0
  have := mul_le_mul_of_nonneg_right (hθγ i) hX0
  unfold weightedError at hX0 this h
  nlinarith
end AutobidSPPE
end

section
namespace AutobidSPPE
namespace FD2
theorem resp_eq {n : ℕ} (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i)
    (hρ : ∀ i, 0 < ρ i) (tie : TieRule n) (α : Fin n → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) :
    response vbar ρ tie α i = endpointResponse vbar ρ (fun j => vbar j * α j) i / vbar i := by
  have h := ((section_2_2_core hn vbar ρ hvbar hρ tie).1 α hα i).2
  rw [h]; field_simp [(hvbar i).ne']
theorem resp_mem {n : ℕ} (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i)
    (hρ : ∀ i, 0 < ρ i) (tie : TieRule n) (α : Fin n → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) :
    0 < response vbar ρ tie α i ∧ response vbar ρ tie α i ≤ 1 := by
  rw [resp_eq hn vbar ρ hvbar hρ tie α hα i]
  have hy : ∀ j, 0 ≤ vbar j * α j := fun j => mul_nonneg (hvbar j).le (hα j).1
  obtain ⟨h1, h2, -⟩ := EB_spec vbar ρ hvbar hρ _ hy i
  have hm : 0 < min (vbar i) (4 * ρ i) := lt_min (hvbar i) (by linarith [hρ i])
  constructor
  · exact div_pos (lt_of_lt_of_le hm h1) (hvbar i)
  · rw [div_le_one (hvbar i)]; exact h2
theorem resp_one {n : ℕ} (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i)
    (hρ : ∀ i, 0 < ρ i) (tie : TieRule n) (α : Fin n → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) (hi : vbar i ≤ 4 * ρ i) : response vbar ρ tie α i = 1 := by
  rw [resp_eq hn vbar ρ hvbar hρ tie α hα i]
  have hy : ∀ j, 0 ≤ vbar j * α j := fun j => mul_nonneg (hvbar j).le (hα j).1
  obtain ⟨h1, h2, -⟩ := EB_spec vbar ρ hvbar hρ _ hy i
  rw [min_eq_left hi] at h1
  rw [le_antisymm h2 h1]; exact div_self (hvbar i).ne'
theorem iter_mem {n : ℕ} (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i)
    (hρ : ∀ i, 0 < ρ i) (tie : TieRule n) (τ : Fin n → ℝ) (hτ : ∀ i, 0 < τ i ∧ τ i ≤ 1)
    (α0 : Fin n → ℝ) (hα0 : ∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ t i, iterate vbar ρ tie τ α0 t i ∈ Set.Icc (0 : ℝ) 1 := by
  intro t
  induction t with
  | zero => exact hα0
  | succ t ih =>
    intro i
    have hr := resp_mem hn vbar ρ hvbar hρ tie _ ih i
    have ha := ih i
    obtain ⟨hτ0, hτ1⟩ := hτ i
    simp only [iterate]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 hτ1) ha.1, mul_nonneg hτ0.le hr.1.le]
    · nlinarith [mul_nonneg (sub_nonneg.2 hτ1) (sub_nonneg.2 ha.2),
        mul_nonneg hτ0.le (sub_nonneg.2 hr.2)]
theorem iter_succ {n : ℕ} (vbar ρ : Fin n → ℝ) (tie : TieRule n) (τ α0 : Fin n → ℝ) (t : ℕ) :
    iterate vbar ρ tie τ α0 (t + 1) = iterate vbar ρ tie τ (iterate vbar ρ tie τ α0 t) 1 := by
  funext i; simp only [iterate]
theorem iter_endpoint {n : ℕ} (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i)
    (hρ : ∀ i, 0 < ρ i) (tie : TieRule n) (τ : Fin n → ℝ) (hτ : ∀ i, 0 < τ i ∧ τ i ≤ 1)
    (α0 : Fin n → ℝ) (hα0 : ∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ t, (fun i => vbar i * iterate vbar ρ tie τ α0 t i) =
      endpointIterate vbar ρ τ (fun i => vbar i * α0 i) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    simp only [iterate, endpointIterate]
    rw [← ih, resp_eq hn vbar ρ hvbar hρ tie _ (iter_mem hn vbar ρ hvbar hρ tie τ hτ α0 hα0 t) i]
    field_simp [(hvbar i).ne']
theorem W_pos {n : ℕ} (vhat ρ : Fin n → ℝ) : 0 < W vhat ρ := by
  unfold W; exact lt_of_lt_of_le two_pos (le_max_left _ _)
theorem one_le_W {n : ℕ} (vhat ρ : Fin n → ℝ) : 1 ≤ W vhat ρ := by
  unfold W; exact le_trans (by norm_num) (le_max_left _ _)
theorem we_nonneg {n : ℕ} (vbar vhat ρ y : Fin n → ℝ) :
    0 ≤ weightedError vbar vhat ρ y := by
  unfold weightedError
  apply Real.iSup_nonneg
  intro i
  exact div_nonneg (abs_nonneg _) (pow_nonneg (W_pos vhat ρ).le _)
theorem we_le {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (y : Fin n → ℝ) (hy : y ∈ endpointBox vbar ρ) :
    weightedError vbar vhat ρ y ≤ supU vhat := by
  have hvb : ∀ i, 0 < vbar i := fun i => (hvbar i).1
  have hvh : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨hU, hUi⟩ := supU_spec (by omega) vhat hvh
  unfold weightedError
  apply Real.iSup_le _ hU.le
  intro i
  have hc := condEq_spec hn vbar vhat ρ hvbar hρ (i.val + 1) (by omega) y hy
  have hb := box_pos vbar ρ hvb hρ _ hc.1.1 i
  have hb' := box_pos vbar ρ hvb hρ _ hy i
  have he : |condError vbar ρ i y| ≤ supU vhat := by
    unfold condError target
    rw [abs_le]
    constructor <;> linarith [hUi i, (hvbar i).2]
  calc |condError vbar ρ i y| / W vhat ρ ^ i.val ≤ |condError vbar ρ i y| := by
        apply div_le_self (abs_nonneg _) (one_le_pow₀ (one_le_W vhat ρ))
    _ ≤ supU vhat := he
theorem ystar_exists {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i) :
    ∃ ystar : Fin n → ℝ, IsCondEq vbar ρ n ystar ∧ ∀ z, IsCondEq vbar ρ n z → z = ystar := by
  obtain ⟨z, ⟨hz, -⟩, hu⟩ := condEq_EU hn vbar vhat ρ hvbar hρ n le_rfl 0
    (fun j hj => absurd j.isLt (by omega))
  exact ⟨z, hz, fun w hw => hu w ⟨hw, fun j hj => absurd j.isLt (by omega)⟩⟩
theorem floor_le_min {n : ℕ} (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i)
    (hρ : ∀ i, 0 < ρ i) (i : Fin n) :
    endpointFloor vbar ρ i ≤ min (vbar i) (4 * ρ i) := by
  unfold endpointFloor
  have := hvbar i; have := hρ i
  rcases le_total (vbar i / 2) (2 * ρ i) with h | h
  · rw [min_eq_left h]; exact le_min (by linarith) (by linarith)
  · rw [min_eq_right h]; exact le_min (by linarith) (by linarith)
theorem sppe_condEq {n : ℕ} (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i)
    (hρ : ∀ i, 0 < ρ i) (tie : TieRule n) (α : Fin n → ℝ) (hα : IsBayesianSPPE vbar ρ tie α) :
    (∀ i, α i ∈ Set.Icc (0 : ℝ) 1) ∧ IsCondEq vbar ρ n (fun i => vbar i * α i) := by
  obtain ⟨hmem, hfix⟩ := ((section_2_2_core hn vbar ρ hvbar hρ tie).2 α).1 hα
  have hEB : ∀ i, endpointResponse vbar ρ (fun j => vbar j * α j) i = vbar i * α i := by
    intro i; rw [((section_2_2_core hn vbar ρ hvbar hρ tie).1 α hmem i).2, hfix i]
  have hy : ∀ j, 0 ≤ vbar j * α j := fun j => mul_nonneg (hvbar j).le (hmem j).1
  refine ⟨hmem, ⟨fun i => ⟨?_, ?_⟩, fun i _ => (hEB i).symm⟩⟩
  · have h1 := (EB_spec vbar ρ hvbar hρ _ hy i).1
    rw [hEB i] at h1
    exact le_trans (floor_le_min vbar ρ hvbar hρ i) h1
  · have := (hmem i).2; have := hvbar i; nlinarith
theorem condEq_sppe {n : ℕ} (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i)
    (hρ : ∀ i, 0 < ρ i) (tie : TieRule n) (y : Fin n → ℝ) (hy : IsCondEq vbar ρ n y) :
    IsBayesianSPPE vbar ρ tie (fun i => y i / vbar i) := by
  have hyv : (fun j => vbar j * (fun i => y i / vbar i) j) = y := by
    funext j; field_simp [(hvbar j).ne']
  have hmem : ∀ i, (fun i => y i / vbar i) i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have hb := box_pos vbar ρ hvbar hρ y hy.1 i
    exact ⟨div_nonneg hb.2.1.le (hvbar i).le, (div_le_one (hvbar i)).2 hb.2.2.1⟩
  refine ((section_2_2_core hn vbar ρ hvbar hρ tie).2 _).2 ⟨hmem, fun i => ?_⟩
  rw [resp_eq hn vbar ρ hvbar hρ tie _ hmem i, hyv, ← hy.2 i i.isLt]
theorem pot_facts {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (α : Fin n → ℝ) (hy : (fun i => vbar i * α i) ∈ endpointBox vbar ρ) :
    (∀ i, α i ∈ Set.Icc (0 : ℝ) 1) ∧
    0 ≤ potential vbar vhat ρ α ∧ potential vbar vhat ρ α ≤ 1 ∧
    weightedError vbar vhat ρ (fun i => vbar i * α i) ≤ supU vhat * Real.sqrt (potential vbar vhat ρ α) ∧
    (∀ i, vbar i ≤ 4 * ρ i → (1 - α i) ^ 2 ≤ potential vbar vhat ρ α) := by
  have hvb : ∀ i, 0 < vbar i := fun i => (hvbar i).1
  have hvh : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨hU, -⟩ := supU_spec (by omega) vhat hvh
  have hmem : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have hb := box_pos vbar ρ hvb hρ _ hy i
    have h1 := hb.2.1; have h2 := hb.2.2.1
    have := hvb i
    constructor
    · exact (pos_of_mul_pos_right h1 (hvb i).le).le
    · nlinarith
  have hE0 := we_nonneg vbar vhat ρ (fun i => vbar i * α i)
  have hE1 := we_le hn vbar vhat ρ hvbar hρ _ hy
  have hbdd : BddAbove (Set.range fun i : {i : Fin n // vbar i ≤ 4 * ρ i} => (1 - α i.1) ^ 2) :=
    (Set.finite_range _).bddAbove
  have hS0 : 0 ≤ ⨆ i : {i : Fin n // vbar i ≤ 4 * ρ i}, (1 - α i.1) ^ 2 :=
    Real.iSup_nonneg (fun _ => sq_nonneg _)
  have hV0 : 0 ≤ potential vbar vhat ρ α := le_trans hS0 (le_max_right _ _)
  refine ⟨hmem, hV0, ?_, ?_, ?_⟩
  · unfold potential
    apply max_le
    · rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ hE0 hE1 2
    · apply Real.iSup_le _ zero_le_one
      intro i
      have := hmem i.1
      rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith [this.1, this.2]
  · have h1 : weightedError vbar vhat ρ (fun i => vbar i * α i) ^ 2 / supU vhat ^ 2 ≤
        potential vbar vhat ρ α := le_max_left _ _
    have h2 : weightedError vbar vhat ρ (fun i => vbar i * α i) / supU vhat ≤
        Real.sqrt (potential vbar vhat ρ α) := by
      rw [← Real.sqrt_sq (div_nonneg hE0 hU.le)]
      apply Real.sqrt_le_sqrt
      rw [div_pow]; exact h1
    rw [div_le_iff₀ hU] at h2; linarith
  · intro i hi
    exact le_trans (le_ciSup hbdd ⟨i, hi⟩) (le_max_right _ _)
theorem dist_bound {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (α : Fin n → ℝ) (hy : (fun i => vbar i * α i) ∈ endpointBox vbar ρ)
    (ystar : Fin n → ℝ) (hstar : IsCondEq vbar ρ n ystar) :
    ‖(fun i => vbar i * α i) - ystar‖ ≤
      Ctri vhat ρ * W vhat ρ ^ (n - 1) * supU vhat * Real.sqrt (potential vbar vhat ρ α) := by
  have hvh : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨h1, h2⟩ := (lemma_2_16_core hn vbar vhat ρ hvbar hρ).2 _ hy ystar hstar
  have hE := (pot_facts hn vbar vhat ρ hvbar hρ α hy).2.2.2.1
  have hC : 0 ≤ Ctri vhat ρ * W vhat ρ ^ (n - 1) :=
    mul_nonneg (le_trans zero_le_one (Ctri_spec (by omega) vhat ρ hvh hρ).1)
      (pow_nonneg (W_pos vhat ρ).le _)
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ Ctri vhat ρ * W vhat ρ ^ (n - 1) * (supU vhat * Real.sqrt (potential vbar vhat ρ α)) :=
        mul_le_mul_of_nonneg_left hE hC
    _ = _ := by ring
theorem res_le {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i) (tie : TieRule n)
    (α : Fin n → ℝ) (hy : (fun i => vbar i * α i) ∈ endpointBox vbar ρ) :
    ‖residual vbar ρ tie α‖ ≤ Qres vhat ρ * Real.sqrt (potential vbar vhat ρ α) := by
  have hvb : ∀ i, 0 < vbar i := fun i => (hvbar i).1
  have hvh : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨hmem, hV0, -, -, hI0⟩ := pot_facts hn vbar vhat ρ hvbar hρ α hy
  obtain ⟨ystar, hstar, -⟩ := ystar_exists hn vbar vhat ρ hvbar hρ
  have hd := dist_bound hn vbar vhat ρ hvbar hρ α hy ystar hstar
  have hQ1 : 1 ≤ Qres vhat ρ := le_max_left _ _
  have hsq := Real.sqrt_nonneg (potential vbar vhat ρ α)
  obtain ⟨hrm, hrmi⟩ := rhoMin_spec (by omega) ρ hρ
  have hLr := (Lr_spec (by omega) vhat ρ hvh hρ).1
  have hstarbox := hstar.1
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  unfold residual
  by_cases hi : vbar i ≤ 4 * ρ i
  · rw [resp_one hn vbar ρ hvb hρ tie α hmem i hi]
    have h1 : |α i - 1| ≤ Real.sqrt (potential vbar vhat ρ α) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      have := hI0 i hi; nlinarith
    nlinarith
  · push Not at hi
    rw [resp_eq hn vbar ρ hvb hρ tie α hmem i]
    have hEBs : endpointResponse vbar ρ ystar i = ystar i := (hstar.2 i i.isLt).symm
    have hL := EB_lip_box hn vbar vhat ρ hvbar hρ ystar (fun i => vbar i * α i) hstarbox hy i
    have hc : |vbar i * α i - ystar i| ≤ ‖(fun i => vbar i * α i) - ystar‖ := by
      have := norm_le_pi_norm ((fun i => vbar i * α i) - ystar) i
      rwa [Real.norm_eq_abs] at this
    rw [norm_sub_rev] at hL
    set D := ‖(fun i => vbar i * α i) - ystar‖ with hD
    have hnum : |vbar i * α i - endpointResponse vbar ρ (fun j => vbar j * α j) i| ≤
        (1 + Lr vhat ρ) * D := by
      have : vbar i * α i - endpointResponse vbar ρ (fun j => vbar j * α j) i =
          (vbar i * α i - ystar i) + (endpointResponse vbar ρ ystar i -
            endpointResponse vbar ρ (fun j => vbar j * α j) i) := by rw [hEBs]; ring
      rw [this]
      calc _ ≤ |vbar i * α i - ystar i| + |endpointResponse vbar ρ ystar i -
            endpointResponse vbar ρ (fun j => vbar j * α j) i| := abs_add_le _ _
        _ ≤ D + Lr vhat ρ * D := add_le_add hc hL
        _ = _ := by ring
    have heq : α i - endpointResponse vbar ρ (fun j => vbar j * α j) i / vbar i =
        (vbar i * α i - endpointResponse vbar ρ (fun j => vbar j * α j) i) / vbar i := by
      field_simp [(hvb i).ne']
    rw [heq, abs_div, abs_of_pos (hvb i)]
    have h4 : 4 * rhoMin ρ ≤ vbar i := by linarith [hrmi i]
    set X := (1 + Lr vhat ρ) * Ctri vhat ρ * W vhat ρ ^ (n - 1) * supU vhat with hX
    have hXnn : 0 ≤ X := by
      have h1 := (Ctri_spec (by omega) vhat ρ hvh hρ).1
      have h2 := (supU_spec (by omega) vhat hvh).1
      have h3 := W_pos vhat ρ
      have h4 : 0 ≤ 1 + Lr vhat ρ := by linarith
      rw [hX]
      exact mul_nonneg (mul_nonneg (mul_nonneg h4 (by linarith)) (pow_nonneg h3.le _)) h2.le
    have h5 : (1 + Lr vhat ρ) * D ≤ X * Real.sqrt (potential vbar vhat ρ α) := by
      calc (1 + Lr vhat ρ) * D ≤ (1 + Lr vhat ρ) *
            (Ctri vhat ρ * W vhat ρ ^ (n - 1) * supU vhat * Real.sqrt (potential vbar vhat ρ α)) :=
            mul_le_mul_of_nonneg_left hd (by linarith)
        _ = _ := by rw [hX]; ring
    calc _ ≤ X * Real.sqrt (potential vbar vhat ρ α) / vbar i :=
          div_le_div_of_nonneg_right (le_trans hnum h5) (hvb i).le
      _ ≤ X * Real.sqrt (potential vbar vhat ρ α) / (4 * rhoMin ρ) :=
          div_le_div_of_nonneg_left (mul_nonneg hXnn hsq) (by positivity) h4
      _ = X / (4 * rhoMin ρ) * Real.sqrt (potential vbar vhat ρ α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hsq
end FD2
theorem lemma_2_18_core {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i)
    (τ : Fin n → ℝ) (hτ : StepCondition vhat ρ τ) (tie : TieRule n) :
    ∀ α : Fin n → ℝ, (fun i => vbar i * α i) ∈ endpointBox vbar ρ →
      0 ≤ potential vbar vhat ρ α ∧ potential vbar vhat ρ α ≤ 1 ∧
      potential vbar vhat ρ (iterate vbar ρ tie τ α 1) ≤
        theta vhat ρ τ ^ 2 * potential vbar vhat ρ α ∧
      ‖residual vbar ρ tie α‖ ^ 2 ≤ Qres vhat ρ ^ 2 * potential vbar vhat ρ α ∧
      Qres vhat ρ ^ 2 * potential vbar vhat ρ α ≤
        Qres vhat ρ ^ 2 / (1 - theta vhat ρ τ ^ 2) *
          (potential vbar vhat ρ α - potential vbar vhat ρ (iterate vbar ρ tie τ α 1)) := by
  intro α hy
  have hvb : ∀ i, 0 < vbar i := fun i => (hvbar i).1
  have hvh : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨hmem, hV0, hV1, -, hI0⟩ := FD2.pot_facts hn vbar vhat ρ hvbar hρ α hy
  obtain ⟨hθ0, hθ1, -, hθτ⟩ := theta_spec (by omega) vhat ρ τ hvh hρ hτ
  have hplus : (fun i => vbar i * iterate vbar ρ tie τ α 1 i) =
      fun i => (fun i => vbar i * α i) i - τ i * endpointResidual vbar ρ (fun i => vbar i * α i) i := by
    funext i; simp only [iterate, endpointResidual]
    rw [FD2.resp_eq hn vbar ρ hvb hρ tie α hmem i]; field_simp [(hvb i).ne']; ring
  have hcontr := (lemma_2_17_core hn vbar vhat ρ hvbar hρ τ hτ).2.2 _ hy
  rw [← hplus] at hcontr
  have hU := (supU_spec (by omega) vhat hvh).1
  have hVplus : potential vbar vhat ρ (iterate vbar ρ tie τ α 1) ≤
      theta vhat ρ τ ^ 2 * potential vbar vhat ρ α := by
    refine max_le ?_ ?_
    · have hE := pow_le_pow_left₀ (FD2.we_nonneg vbar vhat ρ _) hcontr 2
      have hA : weightedError vbar vhat ρ (fun i => vbar i * α i) ^ 2 / supU vhat ^ 2 ≤
          potential vbar vhat ρ α := le_max_left _ _
      calc _ ≤ (theta vhat ρ τ * weightedError vbar vhat ρ (fun i => vbar i * α i)) ^ 2 /
            supU vhat ^ 2 := div_le_div_of_nonneg_right hE (by positivity)
        _ = theta vhat ρ τ ^ 2 *
            (weightedError vbar vhat ρ (fun i => vbar i * α i) ^ 2 / supU vhat ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hA (sq_nonneg _)
    · apply Real.iSup_le _ (mul_nonneg (sq_nonneg _) hV0)
      rintro ⟨i, hi⟩
      have hr := FD2.resp_one hn vbar ρ hvb hρ tie α hmem i hi
      have he : 1 - iterate vbar ρ tie τ α 1 i = (1 - τ i) * (1 - α i) := by
        simp only [iterate]; rw [hr]; ring
      show (1 - iterate vbar ρ tie τ α 1 i) ^ 2 ≤ _
      rw [he, mul_pow]
      have h1 : (1 - τ i) ^ 2 ≤ theta vhat ρ τ ^ 2 :=
        pow_le_pow_left₀ (hθτ i).1 (hθτ i).2 2
      calc _ ≤ theta vhat ρ τ ^ 2 * (1 - α i) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hI0 i hi) (sq_nonneg _)
  have hres := FD2.res_le hn vbar vhat ρ hvbar hρ tie α hy
  have hres2 : ‖residual vbar ρ tie α‖ ^ 2 ≤ Qres vhat ρ ^ 2 * potential vbar vhat ρ α := by
    have := pow_le_pow_left₀ (norm_nonneg _) hres 2
    rwa [mul_pow, Real.sq_sqrt hV0] at this
  refine ⟨hV0, hV1, hVplus, hres2, ?_⟩
  have hθ2 : theta vhat ρ τ ^ 2 < 1 := by nlinarith
  have h1θ : 0 < 1 - theta vhat ρ τ ^ 2 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1θ]
  calc Qres vhat ρ ^ 2 * potential vbar vhat ρ α * (1 - theta vhat ρ τ ^ 2) =
        Qres vhat ρ ^ 2 * (potential vbar vhat ρ α * (1 - theta vhat ρ τ ^ 2)) := by ring
    _ ≤ Qres vhat ρ ^ 2 * (potential vbar vhat ρ α -
          potential vbar vhat ρ (iterate vbar ρ tie τ α 1)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
theorem lemma_2_20_core {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i)
    (tie : TieRule n) :
    ∀ αstar : Fin n → ℝ, IsBayesianSPPE vbar ρ tie αstar →
      ∀ α : Fin n → ℝ, (fun i => vbar i * α i) ∈ endpointBox vbar ρ →
        ‖α - αstar‖ ≤ Perr vhat ρ * Real.sqrt (potential vbar vhat ρ α) := by
  intro αstar hstar α hy
  have hvb : ∀ i, 0 < vbar i := fun i => (hvbar i).1
  have hvh : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨hsm, hsc⟩ := FD2.sppe_condEq hn vbar ρ hvb hρ tie αstar hstar
  have hfix := (((section_2_2_core hn vbar ρ hvb hρ tie).2 αstar).1 hstar).2
  obtain ⟨hmem, hV0, -, -, hI0⟩ := FD2.pot_facts hn vbar vhat ρ hvbar hρ α hy
  have hd := FD2.dist_bound hn vbar vhat ρ hvbar hρ α hy _ hsc
  have hP1 : 1 ≤ Perr vhat ρ := le_max_left _ _
  have hsq := Real.sqrt_nonneg (potential vbar vhat ρ α)
  obtain ⟨hrm, hrmi⟩ := rhoMin_spec (by omega) ρ hρ
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply]
  by_cases hi : vbar i ≤ 4 * ρ i
  · have h1 : αstar i = 1 := by
      rw [← hfix i]; exact FD2.resp_one hn vbar ρ hvb hρ tie αstar hsm i hi
    rw [h1]
    have h2 : |α i - 1| ≤ Real.sqrt (potential vbar vhat ρ α) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      have := hI0 i hi; nlinarith
    nlinarith
  · push Not at hi
    have hc : |vbar i * α i - vbar i * αstar i| ≤
        ‖(fun i => vbar i * α i) - fun i => vbar i * αstar i‖ := by
      have := norm_le_pi_norm ((fun i => vbar i * α i) - fun i => vbar i * αstar i) i
      rwa [Real.norm_eq_abs] at this
    have heq : α i - αstar i = (vbar i * α i - vbar i * αstar i) / vbar i := by
      field_simp [(hvb i).ne']
    rw [heq, abs_div, abs_of_pos (hvb i)]
    have h4 : 4 * rhoMin ρ ≤ vbar i := by linarith [hrmi i]
    set X := Ctri vhat ρ * W vhat ρ ^ (n - 1) * supU vhat with hX
    have hXnn : 0 ≤ X := by
      have h1 := (Ctri_spec (by omega) vhat ρ hvh hρ).1
      have h2 := (supU_spec (by omega) vhat hvh).1
      have h3 := FD2.W_pos vhat ρ
      rw [hX]
      exact mul_nonneg (mul_nonneg (by linarith) (pow_nonneg h3.le _)) h2.le
    calc _ ≤ X * Real.sqrt (potential vbar vhat ρ α) / vbar i :=
          div_le_div_of_nonneg_right (le_trans hc hd) (hvb i).le
      _ ≤ X * Real.sqrt (potential vbar vhat ρ α) / (4 * rhoMin ρ) :=
          div_le_div_of_nonneg_left (mul_nonneg hXnn hsq) (by positivity) h4
      _ = X / (4 * rhoMin ρ) * Real.sqrt (potential vbar vhat ρ α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hsq
namespace FD2
theorem tau_bounds {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (τ : Fin n → ℝ) (hτ : StepCondition vhat ρ τ) : ∀ i, 0 < τ i ∧ τ i ≤ 1 := by
  have hvh : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  intro i
  have := (step_spec (by omega) vhat ρ τ hvh hρ hτ).1 i
  exact ⟨this.1, this.2.2.le⟩
theorem iter_box {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (tie : TieRule n) (τ : Fin n → ℝ) (hτ : StepCondition vhat ρ τ)
    (α0 : Fin n → ℝ) (hα0 : ∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (ht : T0 τ ≤ t) :
    (fun i => vbar i * iterate vbar ρ tie τ α0 t i) ∈ endpointBox vbar ρ := by
  have hvb : ∀ i, 0 < vbar i := fun i => (hvbar i).1
  have hτ' := tau_bounds hn vbar vhat ρ hvbar hρ τ hτ
  rw [iter_endpoint hn vbar ρ hvb hρ tie τ hτ' α0 hα0 t]
  refine box_entry (by omega) vbar ρ hvb hρ τ hτ' _ (fun i => ⟨?_, ?_⟩) t ht
  · exact mul_nonneg (hvb i).le (hα0 i).1
  · have := (hα0 i).2; have := hvb i; nlinarith
theorem geom {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ)
    (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i) (hρ : ∀ i, 0 < ρ i)
    (tie : TieRule n) (τ : Fin n → ℝ) (hτ : StepCondition vhat ρ τ)
    (α0 : Fin n → ℝ) (hα0 : ∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1)
    (αstar : Fin n → ℝ) (hstar : IsBayesianSPPE vbar ρ tie αstar) (k : ℕ) :
    ‖iterate vbar ρ tie τ α0 (T0 τ + k) - αstar‖ ≤ Perr vhat ρ * theta vhat ρ τ ^ k ∧
    ‖residual vbar ρ tie (iterate vbar ρ tie τ α0 (T0 τ + k))‖ ≤
      Qres vhat ρ * theta vhat ρ τ ^ k := by
  have hvh : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨hθ0, -, -, -⟩ := theta_spec (by omega) vhat ρ τ hvh hρ hτ
  have hV : ∀ k : ℕ, potential vbar vhat ρ (iterate vbar ρ tie τ α0 (T0 τ + k)) ≤
      theta vhat ρ τ ^ (2 * k) := by
    intro k
    induction k with
    | zero =>
      simpa using (pot_facts hn vbar vhat ρ hvbar hρ _
        (iter_box hn vbar vhat ρ hvbar hρ tie τ hτ α0 hα0 (T0 τ + 0) (by omega))).2.2.1
    | succ k ih =>
      have hb := iter_box hn vbar vhat ρ hvbar hρ tie τ hτ α0 hα0 (T0 τ + k) (by omega)
      have h := (lemma_2_18_core hn vbar vhat ρ hvbar hρ τ hτ tie _ hb).2.2.1
      rw [← iter_succ] at h
      rw [show T0 τ + (k + 1) = T0 τ + k + 1 by ring]
      calc _ ≤ _ := h
        _ ≤ theta vhat ρ τ ^ 2 * theta vhat ρ τ ^ (2 * k) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ = _ := by rw [← pow_add]; ring_nf
  have hb := iter_box hn vbar vhat ρ hvbar hρ tie τ hτ α0 hα0 (T0 τ + k) (by omega)
  have hsq : Real.sqrt (potential vbar vhat ρ (iterate vbar ρ tie τ α0 (T0 τ + k))) ≤
      theta vhat ρ τ ^ k := by
    calc _ ≤ Real.sqrt (theta vhat ρ τ ^ (2 * k)) := Real.sqrt_le_sqrt (hV k)
      _ = theta vhat ρ τ ^ k := by
        rw [pow_mul', Real.sqrt_sq (pow_nonneg hθ0.le _)]
  have hP : 0 ≤ Perr vhat ρ := le_trans zero_le_one (le_max_left _ _)
  have hQ : 0 ≤ Qres vhat ρ := le_trans zero_le_one (le_max_left _ _)
  constructor
  · exact le_trans (lemma_2_20_core hn vbar vhat ρ hvbar hρ tie αstar hstar _ hb)
      (mul_le_mul_of_nonneg_left hsq hP)
  · exact le_trans (res_le hn vbar vhat ρ hvbar hρ tie _ hb) (mul_le_mul_of_nonneg_left hsq hQ)
end FD2
theorem theorem_2_19_core {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i)
    (tie : TieRule n) (τ : Fin n → ℝ) (hτ : StepCondition vhat ρ τ) :
    ∀ α0 : Fin n → ℝ, (∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ N : ℕ, 1 ≤ N → ∃ t < N,
        ‖residual vbar ρ tie (iterate vbar ρ tie τ α0 t)‖ ^ 2 ≤ Cres vhat ρ τ / N) ∧
      Summable (fun t => ‖residual vbar ρ tie (iterate vbar ρ tie τ α0 t)‖ ^ 2) ∧
      ∃ αstar : Fin n → ℝ, IsBayesianSPPE vbar ρ tie αstar ∧
        (∀ β, IsBayesianSPPE vbar ρ tie β → β = αstar) ∧
        Filter.Tendsto (iterate vbar ρ tie τ α0) Filter.atTop (nhds αstar) := by
  intro α0 hα0
  have hvb : ∀ i, 0 < vbar i := fun i => (hvbar i).1
  have hvh : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨hθ0, hθ1, -, -⟩ := theta_spec (by omega) vhat ρ τ hvh hρ hτ
  have hτ' := FD2.tau_bounds hn vbar vhat ρ hvbar hρ τ hτ
  obtain ⟨ystar, hys, hyu⟩ := FD2.ystar_exists hn vbar vhat ρ hvbar hρ
  have hstar := FD2.condEq_sppe hn vbar ρ hvb hρ tie ystar hys
  set αstar : Fin n → ℝ := fun i => ystar i / vbar i with hαstar
  have huniq : ∀ β, IsBayesianSPPE vbar ρ tie β → β = αstar := by
    intro β hβ
    have h := hyu _ (FD2.sppe_condEq hn vbar ρ hvb hρ tie β hβ).2
    funext i
    have hi : vbar i * β i = ystar i := congrFun h i
    show β i = ystar i / vbar i
    rw [← hi]; field_simp [(hvb i).ne']
  set a : ℕ → ℝ := fun t => ‖residual vbar ρ tie (iterate vbar ρ tie τ α0 t)‖ ^ 2 with ha
  set Q := Qres vhat ρ
  set θ := theta vhat ρ τ
  have hmem := FD2.iter_mem hn vbar ρ hvb hρ tie τ hτ' α0 hα0
  have ha0 : ∀ t, 0 ≤ a t := fun t => sq_nonneg _
  have ha1 : ∀ t, a t ≤ 1 := by
    intro t
    have : ‖residual vbar ρ tie (iterate vbar ρ tie τ α0 t)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      unfold residual
      have h1 := hmem t i
      have h2 := FD2.resp_mem hn vbar ρ hvb hρ tie _ (hmem t) i
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    exact pow_le_one₀ (norm_nonneg _) this
  have hθ2 : 0 ≤ θ ^ 2 := sq_nonneg _
  have hθ21 : θ ^ 2 < 1 := by nlinarith
  have hgeo : ∀ k, a (T0 τ + k) ≤ Q ^ 2 * (θ ^ 2) ^ k := by
    intro k
    have h := (FD2.geom hn vbar vhat ρ hvbar hρ tie τ hτ α0 hα0 αstar hstar k).2
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    calc a (T0 τ + k) ≤ (Q * θ ^ k) ^ 2 := this
      _ = Q ^ 2 * (θ ^ 2) ^ k := by ring
  set b : ℕ → ℝ := fun t => if t < T0 τ then 1 else Q ^ 2 * (θ ^ 2) ^ (t - T0 τ) with hb
  have hab : ∀ t, a t ≤ b t := by
    intro t
    by_cases ht : t < T0 τ
    · simp only [hb, if_pos ht]; exact ha1 t
    · simp only [hb, if_neg ht]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 ht)
      rw [Nat.add_sub_cancel_left]; exact hgeo k
  have hb0 : ∀ t, 0 ≤ b t := fun t => le_trans (ha0 t) (hab t)
  have hsumb : ∀ N, ∑ t ∈ Finset.range N, b t ≤ Cres vhat ρ τ := by
    intro N
    calc ∑ t ∈ Finset.range N, b t ≤ ∑ t ∈ Finset.range (T0 τ + N), b t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
            (fun t _ _ => hb0 t)
      _ = ∑ t ∈ Finset.range (T0 τ), b t + ∑ k ∈ Finset.range N, b (T0 τ + k) :=
          Finset.sum_range_add _ _ _
      _ = (T0 τ : ℝ) + Q ^ 2 * ∑ k ∈ Finset.range N, (θ ^ 2) ^ k := by
          congr 1
          · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun t ht => by
              simp only [hb, if_pos (Finset.mem_range.1 ht)])]
            simp
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            simp only [hb, if_neg (by omega : ¬ (T0 τ + k < T0 τ)), Nat.add_sub_cancel_left]
      _ ≤ (T0 τ : ℝ) + Q ^ 2 * (1 / (1 - θ ^ 2)) := by
          gcongr
          have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hθ2 hθ21
          rwa [← Finset.range_eq_Ico, pow_zero] at this
      _ = Cres vhat ρ τ := by unfold Cres; ring
  refine ⟨fun N hN => ?_, ?_, αstar, hstar, huniq, ?_⟩
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hs : ∑ t ∈ Finset.range N, a t ≤ ∑ t ∈ Finset.range N, (fun _ => Cres vhat ρ τ / N) t := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hNpos.ne']
      exact le_trans (Finset.sum_le_sum (fun t _ => hab t)) (hsumb N)
    obtain ⟨t, ht, h⟩ := Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.2 hN⟩ hs
    exact ⟨t, Finset.mem_range.1 ht, h⟩
  · apply Summable.of_nonneg_of_le ha0 hab
    rw [← summable_nat_add_iff (T0 τ)]
    have hs := (summable_geometric_of_lt_one hθ2 hθ21).mul_left (Q ^ 2)
    refine hs.congr (fun k => ?_)
    simp only [hb, if_neg (by omega : ¬ (k + T0 τ < T0 τ)), Nat.add_sub_cancel]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Filter.Tendsto (fun t => Perr vhat ρ * θ ^ (t - T0 τ)) Filter.atTop (nhds 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).comp
        (Filter.tendsto_sub_atTop_nat (T0 τ))).const_mul (Perr vhat ρ)
      simpa using this
    refine squeeze_zero' (Filter.Eventually.of_forall (fun t => norm_nonneg _)) ?_ hlim
    rw [Filter.eventually_atTop]
    refine ⟨T0 τ, fun t ht => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_sub_cancel_left]
    exact (FD2.geom hn vbar vhat ρ hvbar hρ tie τ hτ α0 hα0 αstar hstar k).1
theorem theorem_2_21_core {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i)
    (tie : TieRule n) (τ : Fin n → ℝ) (hτ : StepCondition vhat ρ τ) :
    ∀ α0 : Fin n → ℝ, (∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ αstar : Fin n → ℝ, IsBayesianSPPE vbar ρ tie αstar → ∀ t : ℕ, T0 τ ≤ t →
        ‖iterate vbar ρ tie τ α0 t - αstar‖ ≤ Perr vhat ρ * theta vhat ρ τ ^ (t - T0 τ) ∧
        ‖residual vbar ρ tie (iterate vbar ρ tie τ α0 t)‖ ≤
          Qres vhat ρ * theta vhat ρ τ ^ (t - T0 τ) := by
  intro α0 hα0 αstar hstar t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left]
  exact FD2.geom hn vbar vhat ρ hvbar hρ tie τ hτ α0 hα0 αstar hstar k
theorem theorem_2_2_core {n : ℕ} (hn : 2 ≤ n) (vbar vhat ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i ∧ vbar i ≤ vhat i)
    (hρ : ∀ i, 0 < ρ i)
    (tie : TieRule n) (τ : Fin n → ℝ) (hτ : StepCondition vhat ρ τ) :
    0 < theta vhat ρ τ ∧ theta vhat ρ τ < 1 ∧
    ∃ αstar : Fin n → ℝ, IsBayesianSPPE vbar ρ tie αstar ∧
      (∀ β, IsBayesianSPPE vbar ρ tie β → β = αstar) ∧
      ∀ α0 : Fin n → ℝ, (∀ i, α0 i ∈ Set.Icc (0 : ℝ) 1) →
        Filter.Tendsto (iterate vbar ρ tie τ α0) Filter.atTop (nhds αstar) ∧
        (∀ N : ℕ, 1 ≤ N → ∃ t < N,
          ‖residual vbar ρ tie (iterate vbar ρ tie τ α0 t)‖ ^ 2 ≤
            ((T0 τ : ℝ) + Qres vhat ρ ^ 2 / (1 - theta vhat ρ τ ^ 2)) / N) ∧
        ∀ k : ℕ,
          ‖iterate vbar ρ tie τ α0 (T0 τ + k) - αstar‖ ≤ Perr vhat ρ * theta vhat ρ τ ^ k ∧
          ‖residual vbar ρ tie (iterate vbar ρ tie τ α0 (T0 τ + k))‖ ≤
            Qres vhat ρ * theta vhat ρ τ ^ k := by
  have hvh : ∀ i, 0 < vhat i := fun i => lt_of_lt_of_le (hvbar i).1 (hvbar i).2
  obtain ⟨hθ0, hθ1, -⟩ := lemma_2_17_core hn vbar vhat ρ hvbar hρ τ hτ
  refine ⟨hθ0, hθ1, ?_⟩
  have h0 : ∀ i : Fin n, (0 : Fin n → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := fun i => by simp
  obtain ⟨-, -, αstar, hstar, huniq, -⟩ := theorem_2_19_core hn vbar vhat ρ hvbar hρ tie τ hτ 0 h0
  refine ⟨αstar, hstar, huniq, fun α0 hα0 => ?_⟩
  obtain ⟨hmin, -, α', h', -, htend⟩ := theorem_2_19_core hn vbar vhat ρ hvbar hρ tie τ hτ α0 hα0
  have hα' : α' = αstar := huniq α' h'
  subst hα'
  refine ⟨htend, fun N hN => ?_, fun k => ?_⟩
  · obtain ⟨t, ht, hb⟩ := hmin N hN
    exact ⟨t, ht, by simpa [Cres] using hb⟩
  · have := theorem_2_21_core hn vbar vhat ρ hvbar hρ tie τ hτ α0 hα0 α' hstar (T0 τ + k) (by omega)
    simpa using this
end AutobidSPPE
end


