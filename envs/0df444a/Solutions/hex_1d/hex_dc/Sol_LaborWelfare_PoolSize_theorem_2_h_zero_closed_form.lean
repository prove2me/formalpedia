-- Prove2me | solution 1 for LaborWelfare.PoolSize.theorem_2_h_zero_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T03:06:00.54604+00:00
-- url     : https://prove2.me/submissions/a3ecd0df-5995-466c-aa62-7846fe631255

import Mathlib
import Definitions.hex_5e.hex_45.Def_LaborWelfare_PoolSize_Setting
open MeasureTheory Filter Topology
open LaborWelfare.PoolSize

lemma Einv_pos' (M : Model) (hM : M.Std) : 0 < Einv M := by
  obtain ⟨hv, hL, hh, hb, hF, ha, hab, hsupp⟩ := hM
  have hae : ∀ᵐ a ∂M.F, a ∈ Set.Icc M.alo M.ahi := by
    have := (measure_eq_zero_iff_ae_notMem).1 hsupp
    filter_upwards [this] with a ha
    simpa using ha
  have hint : Integrable (fun a : ℝ => a⁻¹) M.F := by
    refine Integrable.mono' (integrable_const (M.alo)⁻¹) measurable_inv.aestronglyMeasurable ?_
    filter_upwards [hae] with a hA
    have : 0 < a := lt_of_lt_of_le ha hA.1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr this)]
    exact inv_anti₀ ha hA.1
  have h1 : ∫ _a, (M.ahi)⁻¹ ∂M.F ≤ ∫ a, a⁻¹ ∂M.F := by
    refine integral_mono_ae (integrable_const _) hint ?_
    filter_upwards [hae] with a hA
    have : 0 < a := lt_of_lt_of_le ha hA.1
    exact inv_anti₀ this hA.2
  have h2 : ∫ _a, (M.ahi)⁻¹ ∂M.F = (M.ahi)⁻¹ := by
    simp
  unfold Einv
  have : 0 < (M.ahi)⁻¹ := inv_pos.mpr (lt_of_lt_of_le ha hab)
  linarith

lemma feas_facts (M : Model) (hM : M.Std) (hh : M.h = 0) (N : ℝ) (hN : 0 < N) (o : Outcome)
    (hf : IsFeasible M N o) :
    0 < o.D ∧ o.D ≤ o.S ∧ o.p = M.vbar * (1 - o.D / M.Lam) ∧
      o.w * o.D * (N * Einv M) = 2 * o.S ^ 2 := by
  have hM' := hM
  obtain ⟨hv, hL, -, hb, hF, ha, hab, hsupp⟩ := hM
  obtain ⟨hp, hw, hD, hS, hle, hSq, hDe⟩ := hf
  rw [if_pos hh] at hle
  refine ⟨hD, hle, ?_, ?_⟩
  · simp only [hh, zero_mul, add_zero] at hDe
    have hG : G M o.p = o.p / M.vbar := by
      have h0 : 0 ≤ o.p / M.vbar := div_nonneg hp hv.le
      have hlt : G M o.p < 1 := by
        by_contra hcon
        push_neg at hcon
        have : o.D ≤ 0 := by rw [hDe]; nlinarith
        linarith
      unfold G at hlt ⊢
      have hm : min 1 (o.p / M.vbar) < 1 := by
        by_contra hc; push_neg at hc
        have : 1 ≤ max 0 (min 1 (o.p / M.vbar)) := le_trans hc (le_max_right _ _)
        linarith
      have : min 1 (o.p / M.vbar) = o.p / M.vbar := by
        rcases min_choice 1 (o.p / M.vbar) with h | h
        · rw [h] at hm; linarith
        · exact h
      rw [this, max_eq_right h0]
    rw [hG] at hDe
    field_simp at hDe ⊢
    nlinarith [hDe]
  · have hE := Einv_pos' M hM'
    have hpos : 0 < o.w * o.D * N * Einv M / 2 := by
      by_contra hc; push_neg at hc
      rw [hSq, Real.sqrt_eq_zero_of_nonpos hc] at hS
      exact lt_irrefl _ hS
    have := Real.sq_sqrt hpos.le
    rw [← hSq] at this
    nlinarith [this]

lemma main_ineq (v L c D : ℝ) (hc : 0 < c) :
    v * D - c * D ^ 2 = v ^ 2 / (4 * c) - c * (D - v / (2 * c)) ^ 2 := by
  field_simp; ring

lemma profit_eq (M : Model) (hM : M.Std) (hh : M.h = 0) (N : ℝ) (hN : 0 < N) (o : Outcome)
    (hf : IsFeasible M N o) :
    profit o = M.vbar ^ 2 / (4 * (M.vbar / M.Lam + 2 / (N * Einv M)))
      - (M.vbar / M.Lam + 2 / (N * Einv M)) *
          (o.D - M.vbar / (2 * (M.vbar / M.Lam + 2 / (N * Einv M)))) ^ 2
      - 2 * (o.S ^ 2 - o.D ^ 2) / (N * Einv M) := by
  obtain ⟨hD, hle, hp, hw⟩ := feas_facts M hM hh N hN o hf
  have hE := Einv_pos' M hM
  obtain ⟨hv, hL, -⟩ := hM
  have hNE : 0 < N * Einv M := mul_pos hN hE
  have hc : 0 < M.vbar / M.Lam + 2 / (N * Einv M) := by positivity
  have hwD : o.w * o.D = 2 * o.S ^ 2 / (N * Einv M) := by
    field_simp; linarith [hw]
  unfold profit
  have : (o.p - o.w) * o.D = o.p * o.D - o.w * o.D := by ring
  rw [this, hwD, hp]
  set c := M.vbar / M.Lam + 2 / (N * Einv M) with hcdef
  have key := main_ineq M.vbar M.Lam c o.D hc
  have e2 : M.vbar * (1 - o.D / M.Lam) * o.D = M.vbar * o.D - M.vbar / M.Lam * o.D ^ 2 := by
    field_simp
  have e3 : c * o.D ^ 2 = M.vbar / M.Lam * o.D ^ 2 + 2 / (N * Einv M) * o.D ^ 2 := by
    rw [hcdef]; ring
  have e4 : 2 * (o.S ^ 2 - o.D ^ 2) / (N * Einv M) = 2 * o.S ^ 2 / (N * Einv M) - 2 / (N * Einv M) * o.D ^ 2 := by
    field_simp
  rw [e2, e4]
  linarith [key, e3]

theorem solution (M : Model) (hM : M.Std) (hh : M.h = 0) (N : ℝ) (hN : 0 < N) :
    (∃! o : Outcome, IsOptimal M N o) ∧
      ∀ o, IsOptimal M N o →
        o.D = o.S ∧ o.S = M.vbar / (2 * (M.vbar / M.Lam + 2 / (N * Einv M))) ∧
          o.w = M.vbar * M.Lam / (M.vbar * N * Einv M + 2 * M.Lam) := by
  have hE := Einv_pos' M hM
  have hM' := hM
  obtain ⟨hv, hL, -⟩ := hM'
  have hNE : 0 < N * Einv M := mul_pos hN hE
  set c := M.vbar / M.Lam + 2 / (N * Einv M) with hcdef
  have hc : 0 < c := by positivity
  set Ds := M.vbar / (2 * c) with hDs
  have hDspos : 0 < Ds := by positivity
  have hDsL : Ds < M.Lam := by
    rw [hDs, div_lt_iff₀ (by positivity)]
    have : M.vbar < M.Lam * (2 * c) := by
      have : M.Lam * c = M.vbar + 2 * M.Lam / (N * Einv M) := by
        rw [hcdef]; field_simp
      have h2 : 0 < 2 * M.Lam / (N * Einv M) := by positivity
      nlinarith
    exact this
  let ostar : Outcome := ⟨M.vbar * (1 - Ds / M.Lam), 2 * Ds / (N * Einv M), Ds, Ds⟩
  have hfeas : IsFeasible M N ostar := by
    refine ⟨?_, ?_, hDspos, hDspos, ?_, ?_, ?_⟩
    · show 0 ≤ M.vbar * (1 - Ds / M.Lam)
      have : Ds / M.Lam < 1 := (div_lt_one hL).2 hDsL
      exact mul_nonneg hv.le (by linarith)
    · show 0 ≤ 2 * Ds / (N * Einv M)
      positivity
    · rw [if_pos hh]
    · show Ds = Real.sqrt (2 * Ds / (N * Einv M) * Ds * N * Einv M / 2)
      have : 2 * Ds / (N * Einv M) * Ds * N * Einv M / 2 = Ds ^ 2 := by
        field_simp
      rw [this, Real.sqrt_sq hDspos.le]
    · show Ds = M.Lam * (1 - G M (M.vbar * (1 - Ds / M.Lam) + M.h * delay M Ds Ds))
      rw [hh, zero_mul, add_zero]
      have h1 : 0 ≤ 1 - Ds / M.Lam := by
        have : Ds / M.Lam < 1 := (div_lt_one hL).2 hDsL
        linarith
      have h2 : 1 - Ds / M.Lam ≤ 1 := by
        have : 0 ≤ Ds / M.Lam := by positivity
        linarith
      have hG : G M (M.vbar * (1 - Ds / M.Lam)) = 1 - Ds / M.Lam := by
        unfold G
        have : M.vbar * (1 - Ds / M.Lam) / M.vbar = 1 - Ds / M.Lam := by field_simp
        rw [this, min_eq_right h2, max_eq_right h1]
      rw [hG]; field_simp; ring
  have hpstar : profit ostar = M.vbar ^ 2 / (4 * c) := by
    have := profit_eq M hM hh N hN ostar hfeas
    rw [this]
    show _ = _
    simp only [ostar]
    rw [← hDs]
    ring
  have hbest : ∀ o, IsFeasible M N o → profit o ≤ M.vbar ^ 2 / (4 * c) := by
    intro o ho
    have := profit_eq M hM hh N hN o ho
    obtain ⟨hD, hle, -, -⟩ := feas_facts M hM hh N hN o ho
    have h1 : 0 ≤ c * (o.D - Ds) ^ 2 := by positivity
    have h2 : 0 ≤ 2 * (o.S ^ 2 - o.D ^ 2) / (N * Einv M) := by
      apply div_nonneg _ hNE.le
      nlinarith
    rw [← hDs] at this
    linarith
  have hopt : IsOptimal M N ostar := ⟨hfeas, fun o' ho' => by rw [hpstar]; exact hbest o' ho'⟩
  have hchar : ∀ o, IsOptimal M N o → o = ostar := by
    intro o ho
    have hpo := profit_eq M hM hh N hN o ho.1
    obtain ⟨hD, hle, hp, hw⟩ := feas_facts M hM hh N hN o ho.1
    have hge : profit ostar ≤ profit o := ho.2 ostar hfeas
    rw [hpstar, ← hDs] at *
    have h1 : 0 ≤ c * (o.D - Ds) ^ 2 := by positivity
    have h2 : 0 ≤ 2 * (o.S ^ 2 - o.D ^ 2) / (N * Einv M) := by
      apply div_nonneg _ hNE.le
      nlinarith
    have h1' : c * (o.D - Ds) ^ 2 = 0 := by linarith
    have h2' : 2 * (o.S ^ 2 - o.D ^ 2) / (N * Einv M) = 0 := by linarith
    have hDeq : o.D = Ds := by
      have : (o.D - Ds) ^ 2 = 0 := by
        rcases mul_eq_zero.1 h1' with h | h
        · exact absurd h hc.ne'
        · exact h
      nlinarith [sq_nonneg (o.D - Ds), pow_eq_zero_iff (two_ne_zero) |>.1 this]
    have hSeq : o.S = Ds := by
      have : o.S ^ 2 - o.D ^ 2 = 0 := by
        have := (div_eq_zero_iff.1 h2')
        rcases this with h | h
        · linarith
        · exact absurd h hNE.ne'
      have hS0 : 0 < o.S := by linarith
      nlinarith
    have hwe : o.w = 2 * Ds / (N * Einv M) := by
      rw [hDeq, hSeq] at hw
      field_simp
      nlinarith [hw, hDspos]
    have hpe : o.p = M.vbar * (1 - Ds / M.Lam) := by rw [hp, hDeq]
    cases o
    simp only at hDeq hSeq hwe hpe
    simp [ostar, hDeq, hSeq, hwe, hpe]
  refine ⟨⟨ostar, hopt, fun o ho => hchar o ho⟩, ?_⟩
  intro o ho
  have := hchar o ho
  subst this
  refine ⟨rfl, rfl, ?_⟩
  show 2 * Ds / (N * Einv M) = M.vbar * M.Lam / (M.vbar * N * Einv M + 2 * M.Lam)
  rw [hDs, hcdef]
  field_simp
