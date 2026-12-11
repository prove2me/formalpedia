-- Prove2me | solution 1 for TaoFinitaryISP.isp0_imp_fisp2
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:29:19.776716+00:00
-- url     : https://prove2.me/submissions/bd918900-e03e-40c6-93e0-44a2900fa114

import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
import Mathlib

open TaoFinitaryISP
open scoped InnerProductSpace ENNReal NNReal

namespace TaoAux_isp0_imp_fisp2

theorem sq_sum_ne_top (v : L2) : ∑' i, ((‖v i‖₊ : ℝ≥0∞) ^ 2) ≠ ∞ := by
  have h1 : Summable (fun i => ‖v i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.hasSum_norm (by norm_num) v).summable
  have h2 : Summable (fun i => ((‖v i‖₊ ^ 2 : ℝ≥0) : ℝ)) := by
    refine h1.congr fun i => ?_
    simp
  have h3 : Summable (fun i => (‖v i‖₊ ^ 2 : ℝ≥0)) := NNReal.summable_coe.mp h2
  have h4 := ENNReal.tsum_coe_ne_top_iff_summable.mpr h3
  simpa [ENNReal.coe_pow] using h4

theorem tailSq_shift (x : ℕ → ℂ) (M : ℕ) :
    tailSq x M = ∑' k, ((‖x (k + (M - 1))‖₊ : ℝ≥0∞) ^ 2) := by
  unfold tailSq
  have hinj : Function.Injective (fun k : ℕ => k + (M - 1)) := add_left_injective _
  have hsupp : Function.support (fun i => if M ≤ i + 1 then ((‖x i‖₊ : ℝ≥0∞) ^ 2) else 0) ⊆
      Set.range (fun k : ℕ => k + (M - 1)) := by
    intro i hi
    rw [Function.mem_support] at hi
    have hMi : M ≤ i + 1 := by
      by_contra h
      exact hi (if_neg h)
    exact ⟨i - (M - 1), by simp only; omega⟩
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun k => ?_
  rw [if_pos (by omega)]

theorem tail_small (v : L2) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M0 : ℕ, ∀ M ≥ M0, tailSq (fun i => v i) M ≤ ε := by
  have ht := ENNReal.tendsto_sum_nat_add (fun i => ((‖v i‖₊ : ℝ≥0∞) ^ 2)) (sq_sum_ne_top v)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 ht).2 ε hε)
  refine ⟨a + 1, fun M hM => ?_⟩
  have hM1 : a ≤ M - 1 := by omega
  rw [tailSq_shift]
  exact (ha (M - 1) hM1).le

theorem tail_small_fin {m : ℕ} (vs : Fin m → L2) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M0 : ℕ, ∀ i : Fin m, ∀ M ≥ M0, tailSq (fun j => vs i j) M ≤ ε := by
  choose G hG using fun i : Fin m => tail_small (vs i) hε
  exact ⟨Finset.univ.sup G, fun i M hM =>
    hG i M (le_trans (Finset.le_sup (Finset.mem_univ i)) hM)⟩

theorem l2_not_finiteDimensional : ¬ FiniteDimensional ℂ L2 := by
  intro h
  have hon : Orthonormal ℂ (fun i : ℕ => (lp.single 2 i (1 : ℂ) : L2)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left, lp.single_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  haveI : IsNoetherian ℂ L2 := IsNoetherian.iff_fg.mpr h
  exact absurd hon.linearIndependent.finite_of_isNoetherian
    (not_finite_iff_infinite.mpr inferInstance)

theorem isp0_imp_isp1 (h : ISP0) : ISP1 := by
  intro H _ _ _ hH T
  obtain ⟨V, hVc, hVbot, hVtop, hVinv⟩ := h H hH T
  obtain ⟨v0, hv0V, hv0⟩ := (Submodule.ne_bot_iff V).mp hVbot
  have hperp : Vᗮ ≠ ⊥ := by
    intro hp
    haveI : CompleteSpace V := hVc.completeSpace_coe
    exact hVtop (Submodule.orthogonal_eq_bot_iff.mp hp)
  obtain ⟨w0, hw0V, hw0⟩ := (Submodule.ne_bot_iff Vᗮ).mp hperp
  refine ⟨((‖v0‖ : ℂ))⁻¹ • v0, ((‖w0‖ : ℂ))⁻¹ • w0, norm_smul_inv_norm hv0,
    norm_smul_inv_norm hw0, ?_⟩
  intro n
  have hTn : ∀ n : ℕ, ∀ x ∈ V, (T ^ n) x ∈ V := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simpa using hx
    | succ k ih =>
      intro x hx
      rw [pow_succ]
      exact ih _ (hVinv x hx)
  have h1 : (T ^ n) (((‖v0‖ : ℂ))⁻¹ • v0) ∈ V := hTn n _ (V.smul_mem _ hv0V)
  exact (Submodule.mem_orthogonal V _).mp (Vᗮ.smul_mem _ hw0V) _ h1


end TaoAux_isp0_imp_fisp2

open TaoAux_isp0_imp_fisp2

theorem solution : ISP0 → FISP2 := by
  intro h0 F hF ε hε T hT hband
  obtain ⟨v, w, hv, hw, horth⟩ := isp0_imp_isp1 h0 L2 l2_not_finiteDimensional T
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨M1, hM1⟩ := tail_small v hε2
  obtain ⟨M2, hM2⟩ := tail_small w hε2
  refine ⟨max (max M1 M2) 1, lt_max_of_lt_right one_pos, v, w, hv, hw,
    hM1 _ (le_trans (le_max_left M1 M2) (le_max_left _ 1)),
    hM2 _ (le_trans (le_max_right M1 M2) (le_max_left _ 1)), ?_⟩
  intro n _
  rw [horth n, norm_zero]
  positivity
