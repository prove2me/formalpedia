-- Prove2me | solution 1 for LoanInsurance.Liquid.eq_8_indifference
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-19T00:44:00.777547+00:00
-- url     : https://prove2.me/submissions/0c496ffe-cadf-47a1-a32f-d65ddea40535

import Mathlib
import Definitions.hex_48.hex_cb.Def_LoanInsurance_Liquid_Model

open LoanInsurance.Liquid

theorem solution (P : Params) (hP : P.Standing) (e : Profile) (he : P.LiquidEq e)
    (hm0 : 0 < e.m) (hm1 : e.m < 1) (heta : e.eta < P.etaBar) :
    e.pI = P.μ * P.A ∧
      P.ν * P.lam * (e.pI - e.pU) = (1 - P.ν) * (1 - P.μ) * e.pU ∧
      e.pU = P.pUStar := by
  obtain ⟨hA, hμ0, hμψ, hψ1, hν0, hν1, hlam, hetaBar, hF0, hF1, hFmono, _hFcont, _hFle0,
    _hFge⟩ := hP
  obtain ⟨heta0, hetale, hmL0, hmL1, _hm0', _hm1', hlow, hhigh, hins, hpI, hpU, hliq⟩ := he
  -- facts about F(eta)
  have hFlt : P.F e.eta < 1 := by
    have := hFmono ⟨heta0, hetale⟩ ⟨hetaBar.le, le_rfl⟩ heta
    rwa [hF1] at this
  have hFnn : 0 ≤ P.F e.eta := by
    have := hFmono.monotoneOn ⟨le_rfl, hetaBar.le⟩ ⟨heta0, hetale⟩ heta0
    rwa [hF0] at this
  set F := P.F e.eta with hFdef
  -- the uninsured price is positive and below A
  have hpUpos : 0 < e.pU := by
    by_contra h
    push_neg at h
    nlinarith
  set a := F * (1 - e.mL) with ha
  set b := (1 - F) * (1 - e.m) with hb
  have ha0 : 0 ≤ a := mul_nonneg hFnn (by linarith)
  have hb0 : 0 < b := mul_pos (by linarith) (by linarith)
  have hD : e.pU * (P.ν * (a + b) + (1 - P.ν) * ((1 - P.ψ) * a + (1 - P.μ) * b)) =
      P.ν * P.A * (P.ψ * a + P.μ * b) := by
    rw [ha, hb]; linear_combination hpU
  have hDpos : 0 < P.ν * (a + b) + (1 - P.ν) * ((1 - P.ψ) * a + (1 - P.μ) * b) := by
    have h1 : 0 < P.ν * (a + b) := mul_pos hν0 (by linarith)
    have h2 : 0 ≤ (1 - P.ν) * ((1 - P.ψ) * a + (1 - P.μ) * b) := by
      apply mul_nonneg (by linarith)
      have : 0 ≤ (1 - P.ψ) * a := mul_nonneg (by linarith) ha0
      have : 0 ≤ (1 - P.μ) * b := mul_nonneg (by linarith) hb0.le
      linarith
    linarith
  have hpUltA : e.pU < P.A := by
    by_contra h
    push_neg at h
    have hgap : P.ν * P.A * (P.ψ * a + P.μ * b) <
        P.A * (P.ν * (a + b) + (1 - P.ν) * ((1 - P.ψ) * a + (1 - P.μ) * b)) := by
      have h3 : 0 ≤ P.ν * (1 - P.ψ) * a := mul_nonneg (mul_nonneg hν0.le (by linarith)) ha0
      have h4 : 0 < P.ν * (1 - P.μ) * b := mul_pos (mul_pos hν0 (by linarith)) hb0
      have h5 : 0 ≤ (1 - P.ν) * ((1 - P.ψ) * a + (1 - P.μ) * b) := by
        apply mul_nonneg (by linarith)
        have : 0 ≤ (1 - P.ψ) * a := mul_nonneg (by linarith) ha0
        have : 0 ≤ (1 - P.μ) * b := mul_nonneg (by linarith) hb0.le
        linarith
      have hring : (P.ν * (a + b) + (1 - P.ν) * ((1 - P.ψ) * a + (1 - P.μ) * b)) -
          P.ν * (P.ψ * a + P.μ * b) = P.ν * (1 - P.ψ) * a + P.ν * (1 - P.μ) * b +
          (1 - P.ν) * ((1 - P.ψ) * a + (1 - P.μ) * b) := by ring
      have hlt : P.ν * (P.ψ * a + P.μ * b) <
          P.ν * (a + b) + (1 - P.ν) * ((1 - P.ψ) * a + (1 - P.μ) * b) := by linarith
      have := mul_lt_mul_of_pos_left hlt hA
      linarith
    have : P.A * (P.ν * (a + b) + (1 - P.ν) * ((1 - P.ψ) * a + (1 - P.μ) * b)) ≤
        e.pU * (P.ν * (a + b) + (1 - P.ν) * ((1 - P.ψ) * a + (1 - P.μ) * b)) :=
      mul_le_mul_of_nonneg_right h hDpos.le
    linarith
  -- value of an uninsured loan in this price range
  have hvalU : ∀ q, P.valUninsured e.pU q =
      P.ν * P.lam * e.pU + (1 - P.ν) * (q * P.A + (1 - q) * e.pU) := by
    intro q
    unfold Params.valUninsured
    rw [max_eq_left hliq, max_eq_left (by nlinarith : (0:ℝ) ≤ P.lam * e.pU),
      max_eq_right hpUltA.le, max_eq_left hpUpos.le]
    ring
  -- indifference of high-cost lenders, at η = η̄
  have hmem : P.etaBar ∈ Set.Ioc e.eta P.etaBar := ⟨heta, le_rfl⟩
  have hBR1 := (hhigh P.etaBar hmem).1 hm1
  have hBR2 := (hhigh P.etaBar hmem).2 hm0
  have hind : P.valInsured e.pI (P.A - e.k) = P.valUninsured e.pU P.μ := by
    have h1 := hBR1 false true
    have h2 := hBR2 false false
    simp only [Params.payoff] at h1 h2
    simp at h1 h2
    linarith
  -- no screened lender insures
  have hmL : e.mL = 0 := by
    by_contra hne
    have hpos : 0 < e.mL := lt_of_le_of_ne hmL0 (Ne.symm hne)
    have h0 : (0:ℝ) ∈ Set.Icc 0 e.eta := ⟨le_rfl, heta0⟩
    have hBR := (hlow 0 h0).2 hpos
    have h1 := hBR true false
    simp only [Params.payoff] at h1
    simp at h1
    rw [hind, hvalU, hvalU] at h1
    have : 0 < (1 - P.ν) * ((P.ψ - P.μ) * (P.A - e.pU)) :=
      mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
    nlinarith
  -- insurer break-even gives k = (1 - μ) A
  have hmF : 0 < e.m * (1 - F) := mul_pos hm0 (by linarith)
  have hk : e.k = P.A * (1 - P.μ) := by
    rw [hmL] at hins
    have : e.k * (e.m * (1 - F)) = P.A * (1 - P.μ) * (e.m * (1 - F)) := by
      linear_combination hins
    exact mul_right_cancel₀ hmF.ne' this
  have hpIval : e.pI = P.μ * P.A := by rw [hpI, hk]; ring
  have hpInn : 0 ≤ e.pI := by rw [hpIval]; positivity
  -- the insured value
  have hvalI : P.valInsured e.pI (P.A - e.k) = P.ν * P.lam * e.pI + (1 - P.ν) * e.pI := by
    unfold Params.valInsured
    have hle : e.pI ≤ P.lam * e.pI := by
      have : 0 ≤ (P.lam - 1) * e.pI := mul_nonneg (by linarith) hpInn
      linarith
    rw [← hpI, max_eq_left hle, max_self]; ring
  have h8 : P.ν * P.lam * (e.pI - e.pU) = (1 - P.ν) * (1 - P.μ) * e.pU := by
    have := hind
    rw [hvalI, hvalU] at this
    rw [hpIval] at this ⊢
    linear_combination this
  refine ⟨hpIval, h8, ?_⟩
  have hDp : 0 < P.Dp := by
    unfold Params.Dp
    have : 0 < P.ν * P.lam := mul_pos hν0 (by linarith)
    have : 0 ≤ (1 - P.ν) * (1 - P.μ) := mul_nonneg (by linarith) (by linarith)
    linarith
  unfold Params.pUStar
  rw [eq_div_iff hDp.ne']
  unfold Params.Dp
  rw [hpIval] at h8
  linear_combination -h8
