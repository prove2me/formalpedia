-- Prove2me | solution 1 for AmortChanDiv.proposition_17
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T06:44:31.397043+00:00
-- url     : https://prove2.me/submissions/afcec8e1-f346-4088-a764-4f3b6939694b

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences
import Definitions.hex_cd.hex_cc.Def_AmortChanDiv_Discrimination

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

open AmortChanDiv
open RegChannelRenyi (IsCPTP IsDensity idTensor AdaptiveStrategy IsUnitVec pureState traceNorm msqrt fidelity)

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private lemma idTensor_isCPTP {r : Type} [Fintype r] [DecidableEq r]
    {N : MatrixMap a b ℂ} (hN : IsCPTP N) : IsCPTP (idTensor r N) :=
  ⟨IsCompletelyPositive.kron IsCompletelyPositive.id hN.1,
   IsTracePreserving.kron IsTracePreserving.id hN.2⟩

private lemma isDensity_map {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {Φ : MatrixMap c d ℂ} (hΦ : IsCPTP Φ) {ρ : Matrix c c ℂ} (hρ : IsDensity ρ) :
    IsDensity (Φ ρ) :=
  ⟨hΦ.1.IsPositive hρ.1, (hΦ.2 ρ).trans hρ.2⟩

private lemma stateAfter_isDensity {n : ℕ} (S : AdaptiveStrategy a b n)
    {G : MatrixMap a b ℂ} (hG : IsCPTP G) :
    ∀ i : ℕ, i < n → IsDensity (S.stateAfter G i)
  | 0, _ => isDensity_map (idTensor_isCPTP hG) S.init_density
  | i + 1, hi =>
    isDensity_map (idTensor_isCPTP hG)
      (isDensity_map (S.maps_cptp i hi) (stateAfter_isDensity S hG i (Nat.lt_of_succ_lt hi)))

private lemma dmax_nonneg_of_isDensity {d : Type} [Fintype d] [DecidableEq d]
    {ρ σ : Matrix d d ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    (0 : EReal) ≤ dmax ρ σ := by
  refine le_iInf fun l => le_iInf fun hl => ?_
  have htr := hl.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, hσ.2, hρ.2, Complex.real_smul] at htr
  have hre : 0 ≤ (2 : ℝ) ^ l - 1 := by
    have := (RCLike.nonneg_iff.mp htr).1
    simpa using this
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ l := by linarith
  have hl0 : 0 ≤ l := by
    by_contra hlt
    push_neg at hlt
    have : (2 : ℝ) ^ l < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hlt
    linarith
  exact EReal.coe_le_coe_iff.mpr hl0

private lemma psd_trace_mul_re_nonneg {d : Type} [Fintype d] [DecidableEq d]
    {A B : Matrix d d ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let HA : HermitianMat d ℂ := ⟨A, hA.isHermitian⟩
  let HB : HermitianMat d ℂ := ⟨B, hB.isHermitian⟩
  have h := HermitianMat.inner_ge_zero
    (HermitianMat.zero_le_iff (A := HA) |>.mpr hA)
    (HermitianMat.zero_le_iff (A := HB) |>.mpr hB)
  rw [HermitianMat.inner_eq_re_trace] at h
  exact h

private lemma psd_le_mono_rpow {d : Type} [Fintype d] [DecidableEq d]
    {ρ σ : Matrix d d ℂ} (hσ : σ.PosSemidef) {l' l : ℝ} (hll : l' ≤ l)
    (h : (((2 : ℝ) ^ l') • σ - ρ).PosSemidef) :
    (((2 : ℝ) ^ l) • σ - ρ).PosSemidef := by
  have hdiff : (0 : ℝ) ≤ (2 : ℝ) ^ l - (2 : ℝ) ^ l' := by
    linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hll]
  have hsmul : (((2 : ℝ) ^ l - (2 : ℝ) ^ l') • σ).PosSemidef := hσ.smul hdiff
  have heq : ((2 : ℝ) ^ l) • σ - ρ = (((2 : ℝ) ^ l - (2 : ℝ) ^ l') • σ) + (((2 : ℝ) ^ l') • σ - ρ) := by
    rw [sub_smul]
    abel
  rw [heq]
  exact hsmul.add h

theorem solution [Nonempty a] (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (n : ℕ) (hn : 1 ≤ n) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    zetaN ε n N M ≤ chanD dmaxF N M + (((1 / n * Real.logb 2 (1 / (1 - ε)) : ℝ)) : EReal) := by
  by_cases htop : chanD dmaxF N M = ⊤
  · rw [htop]
    have hfin : (((1 / (n : ℝ) * Real.logb 2 (1 / (1 - ε)) : ℝ)) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
    rw [EReal.top_add_of_ne_bot hfin]
    exact le_top
  refine iSup_le fun S => iSup_le fun hS => ?_
  have hC_ge0 : (0 : EReal) ≤ chanD dmaxF N M := by
    refine le_trans (dmax_nonneg_of_isDensity
      (isDensity_map (idTensor_isCPTP hN) S.init_density)
      (isDensity_map (idTensor_isCPTP hM) S.init_density)) ?_
    exact le_iSup_of_le (S.dim 0) (le_iSup_of_le S.init (le_iSup_of_le S.init_density le_rfl))
  have hC_ne_bot : chanD dmaxF N M ≠ ⊥ := by
    intro hb
    rw [hb] at hC_ge0
    exact not_le_of_gt (EReal.bot_lt_coe 0) hC_ge0
  set c : ℝ := (chanD dmaxF N M).toReal
  have hc_eq : (c : EReal) = chanD dmaxF N M := EReal.coe_toReal htop hC_ne_bot
  rw [← hc_eq, ← EReal.coe_add]
  have h_forall_gt : ∀ l : ℝ, c < l →
      rate n (S.errII M) ≤ ((l + 1 / (n : ℝ) * Real.logb 2 (1 / (1 - ε)) : ℝ) : EReal) := by
    intro l hcl
    have h_step : ∀ (k : ℕ) (ρ : Matrix (Fin (k + 1) × a) (Fin (k + 1) × a) ℂ),
        IsDensity ρ →
        (((2 : ℝ) ^ l) • idTensor (Fin (k + 1)) M ρ - idTensor (Fin (k + 1)) N ρ).PosSemidef := by
      intro k ρ hρ
      have hd_lt : dmax (idTensor (Fin (k + 1)) N ρ) (idTensor (Fin (k + 1)) M ρ) < (l : EReal) := by
        refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.mpr hcl)
        rw [hc_eq]
        exact le_iSup_of_le k (le_iSup_of_le ρ (le_iSup_of_le hρ le_rfl))
      rw [dmax] at hd_lt
      obtain ⟨l', hl'⟩ := iInf_lt_iff.mp hd_lt
      obtain ⟨hl'_psd, hl'_lt⟩ := iInf_lt_iff.mp hl'
      exact psd_le_mono_rpow (isDensity_map (idTensor_isCPTP hM) hρ).1
        (le_of_lt (EReal.coe_lt_coe_iff.mp hl'_lt)) hl'_psd
    have h_ind : ∀ i : ℕ, i < n →
        (((2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * l)) • S.stateAfter M i - S.stateAfter N i).PosSemidef := by
      intro i hi
      induction i with
      | zero =>
        have h1 : (((0 + 1 : ℕ) : ℝ) * l) = l := by simp
        rw [h1]
        exact h_step (S.dim 0) S.init S.init_density
      | succ i ih =>
        have hi_lt : i < n := Nat.lt_of_succ_lt hi
        have h_ih := ih hi_lt
        have h_mid_dens : IsDensity (S.maps i (S.stateAfter M i)) :=
          isDensity_map (S.maps_cptp i hi) (stateAfter_isDensity S hM i hi_lt)
        have h_single := h_step (S.dim (i + 1)) (S.maps i (S.stateAfter M i)) h_mid_dens
        have h_map_pos : MatrixMap.IsPositive
            (idTensor (Fin (S.dim (i + 1) + 1)) N ∘ₗ S.maps i) :=
          MatrixMap.IsPositive.comp (S.maps_cptp i hi).1.IsPositive
            (idTensor_isCPTP hN).1.IsPositive
        have h_map_psd :
            (((2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * l)) •
              idTensor (Fin (S.dim (i + 1) + 1)) N (S.maps i (S.stateAfter M i)) -
              S.stateAfter N (i + 1)).PosSemidef := by
          have hcomp := h_map_pos h_ih
          change ((idTensor (Fin (S.dim (i + 1) + 1)) N) (S.maps i
            ((((2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * l) : ℝ) : ℂ) • S.stateAfter M i - S.stateAfter N i))).PosSemidef at hcomp
          rw [map_sub, map_smul, map_sub, map_smul] at hcomp
          simpa [Complex.real_smul, AdaptiveStrategy.stateAfter] using hcomp
        have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * l) := by positivity
        have h_single_scaled := h_single.smul h2pos
        have h_sum := h_single_scaled.add h_map_psd
        have heq :
            (2 : ℝ) ^ (((i + 1 + 1 : ℕ) : ℝ) * l) • S.stateAfter M (i + 1) - S.stateAfter N (i + 1) =
            (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * l) •
              ((2 : ℝ) ^ l • idTensor (Fin (S.dim (i + 1) + 1)) M (S.maps i (S.stateAfter M i)) -
                idTensor (Fin (S.dim (i + 1) + 1)) N (S.maps i (S.stateAfter M i))) +
            ((2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * l) •
              idTensor (Fin (S.dim (i + 1) + 1)) N (S.maps i (S.stateAfter M i)) -
              S.stateAfter N (i + 1)) := by
          rw [smul_sub, smul_smul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have hexp : ((i + 1 : ℕ) : ℝ) * l + l = ((i + 1 + 1 : ℕ) : ℝ) * l := by
            push_cast; ring
          rw [hexp]
          simp only [AdaptiveStrategy.stateAfter]
          abel
        rw [heq]
        exact h_sum
    have h_final := h_ind (n - 1) (Nat.sub_lt hn Nat.one_pos)
    have h_n_eq : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
      have : n - 1 + 1 = n := Nat.sub_add_cancel hn
      rw [this]
    rw [h_n_eq] at h_final
    have h_tr_diff := psd_trace_mul_re_nonneg S.test_isTest.1 h_final
    have h_tr_rewrite :
        (S.test * ((2 : ℝ) ^ ((n : ℝ) * l) • S.stateAfter M (n - 1) - S.stateAfter N (n - 1))).trace.re =
        (2 : ℝ) ^ ((n : ℝ) * l) * S.errII M - (S.test * S.stateAfter N (n - 1)).trace.re := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul]
      simp [AdaptiveStrategy.errII, Complex.real_smul]
    rw [h_tr_rewrite] at h_tr_diff
    have h_N_dens : IsDensity (S.stateAfter N (n - 1)) :=
      stateAfter_isDensity S hN (n - 1) (Nat.sub_lt hn Nat.one_pos)
    have h_errI_sum :
        (S.test * S.stateAfter N (n - 1)).trace.re + S.errI N = 1 := by
      have h1 : (S.test * S.stateAfter N (n - 1)) + ((1 - S.test) * S.stateAfter N (n - 1)) =
          S.stateAfter N (n - 1) := by
        rw [← add_mul, add_sub_cancel, one_mul]
      have h2 := congrArg (fun X => X.trace.re) h1
      rw [Matrix.trace_add, Complex.add_re, h_N_dens.2] at h2
      simpa [AdaptiveStrategy.errI] using h2
    have h_testN_ge : 1 - ε ≤ (S.test * S.stateAfter N (n - 1)).trace.re := by linarith
    have h_1mε_pos : 0 < 1 - ε := by linarith
    have h_errII_bound : 1 - ε ≤ (2 : ℝ) ^ ((n : ℝ) * l) * S.errII M := by linarith
    have h_2pow_pos : 0 < (2 : ℝ) ^ ((n : ℝ) * l) := by positivity
    have h_errII_pos : 0 < S.errII M := by nlinarith
    have h_errII_ge : (1 - ε) * (2 : ℝ) ^ (-((n : ℝ) * l)) ≤ S.errII M := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [mul_inv_le_iff₀ h_2pow_pos]
      linarith
    rw [rate, log2E, if_neg (not_le.mpr h_errII_pos)]
    rw [← EReal.coe_neg, ← EReal.coe_mul]
    apply EReal.coe_le_coe_iff.mpr
    have h_logb_ge : Real.logb 2 ((1 - ε) * (2 : ℝ) ^ (-((n : ℝ) * l))) ≤ Real.logb 2 (S.errII M) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity) h_errII_ge
    have h_logb_eq : Real.logb 2 ((1 - ε) * (2 : ℝ) ^ (-((n : ℝ) * l))) =
        Real.logb 2 (1 - ε) - (n : ℝ) * l := by
      rw [Real.logb_mul (ne_of_gt h_1mε_pos) (by positivity),
          Real.logb_rpow (by norm_num) (by norm_num)]
      ring
    rw [h_logb_eq] at h_logb_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h_inv_logb : Real.logb 2 (1 / (1 - ε)) = -Real.logb 2 (1 - ε) := by
      rw [one_div, Real.logb_inv]
    rw [h_inv_logb]
    have h_mul : (1 / (n : ℝ)) * -Real.logb 2 (S.errII M) ≤
        (1 / (n : ℝ)) * (-(Real.logb 2 (1 - ε) - (n : ℝ) * l)) := by
      apply mul_le_mul_of_nonneg_left (neg_le_neg h_logb_ge) (by positivity)
    calc (1 / (n : ℝ)) * -Real.logb 2 (S.errII M)
        ≤ (1 / (n : ℝ)) * (-(Real.logb 2 (1 - ε) - (n : ℝ) * l)) := h_mul
      _ = l + 1 / (n : ℝ) * -Real.logb 2 (1 - ε) := by
        field_simp
        ring
  by_cases hbot : rate n (S.errII M) = ⊥
  · rw [hbot]; exact bot_le
  have h_rate_ne_top : rate n (S.errII M) ≠ ⊤ := by
    have h1 := h_forall_gt (c + 1) (by linarith)
    intro htop'
    rw [htop'] at h1
    exact not_le_of_gt (EReal.coe_lt_top _) h1
  set r : ℝ := (rate n (S.errII M)).toReal
  have hr_eq : (r : EReal) = rate n (S.errII M) := EReal.coe_toReal h_rate_ne_top hbot
  rw [← hr_eq]
  apply EReal.coe_le_coe_iff.mpr
  apply le_of_forall_pos_le_add
  intro δ hδ
  have h1 : r ≤ c + δ + 1 / (n : ℝ) * Real.logb 2 (1 / (1 - ε)) :=
    EReal.coe_le_coe_iff.mp (by rw [hr_eq]; exact h_forall_gt (c + δ) (by linarith))
  linarith
