-- Prove2me | solution 1 for GlobalTheory.FJZero.bounded_of_moderate_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:05:11.894786+00:00
-- url     : https://prove2.me/submissions/7d76be46-4e53-4bea-9546-6a223bb44168

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_0e.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalDecayHolds
import Definitions.hex_56.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealFlowPeriodsSpanEqTop
import Definitions.hex_ad.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodLatticeCountable
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MahlerCompactness
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Theorems.hex_e1.hex_7f.Thm_GlobalTheory_FJZero_rpow_mul_exp_neg_le
import Theorems.hex_8d.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_maj_pos
import Theorems.hex_f2.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flow_zero
import Theorems.hex_b2.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowCoefficientBounds_nfac_pos
import Theorems.hex_24.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrequencySumBounds_freq_sum_bound
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0d.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_FD_IsotropicThreshold_c_pos
import Theorems.hex_f2.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_FD_IsotropicThreshold_iso_threshold
import Theorems.hex_4a.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_maj_nonneg
import Theorems.hex_9d.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_c_pos
import Theorems.hex_65.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_maj_nonneg
import Theorems.hex_9b.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_FD_MinimumGrowthBounds_minimumSq_nonneg
import Theorems.hex_ed.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_FD_MinimumGrowthBounds_nfac_pos
import Theorems.hex_1b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_c_pos
import Theorems.hex_20.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_TwoSidedBoostBounds_c_pos
import Theorems.hex_02.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_FD_emb_ne_zero
import Theorems.hex_fb.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_m3bExp_holds
import Theorems.hex_3e.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_FD_moderateCoefficientPositivity_holds
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField Complex MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.FD
open scoped Pointwise
open GlobalTheory GlobalTheory.FJZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.FJZero
theorem _root_.solution (X : Data E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ)
    (hsec : X.IsSec la P) (C A : ℝ) (hA0 : 0 ≤ A)
    (hmod : ∀ x ∈ X.dom, X.pnorm la P x ≤ C * X.la1 x ^ (-A))
    (hcusp : ∀ ξ, X.IsIso ξ → ∀ x ∈ X.dom, X.fj la ξ 0 P x = 0) :
    ∃ B : ℝ, ∀ x ∈ X.dom, X.pnorm la P x ≤ B := by
  classical
  obtain ⟨hnn, hdec⟩ := moderateCoefficientPositivity_holds r X la P C A hsec hmod
  obtain ⟨Cη, hCη⟩ := hdec (1 / 2) (by norm_num) (by norm_num)
  set N : ℕ := X.m * X.chiOrd la with hNdef
  have hN : 0 < N := Nat.mul_pos X.m_pos (X.χ_fin la).choose_spec.1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 : (fun τ : X.Ψ => ((N : ℕ) : ℝ) * (τ.1 (1 : E)).re) ∈ X.periods la :=
    AddSubgroup.subset_closure ⟨1, by simp [cc], isIntegral_one, rfl⟩
  set c' : ℝ := 1 / (2 * N) with hc'
  have hc'0 : 0 < c' := by positivity
  have hsupp : ∀ ξ, X.IsIso ξ → ∀ x ∈ X.dom, ∀ ν, X.fj la ξ ν P x ≠ 0 →
      FrequencySumBounds.IsFreq X la ν ∧ c' ≤ ∑ τ, ν τ := by
    intro ξ hξ x hx ν hne
    have h0 := hnn ξ hξ ν x hx hne
    have hfreq : ∀ p ∈ X.periods la, ∃ k : ℤ, 2 * ∑ τ, ν τ * p τ = k := by
      by_contra hf
      apply hne
      unfold Data.fj
      rw [if_neg hf]
    refine ⟨⟨h0, hfreq⟩, ?_⟩
    have hgt : 0 < ∑ τ, ν τ := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun τ _ => h0 τ) fun hz => hne ?_
      have : ν = 0 := funext fun τ =>
        (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => h0 τ).mp hz.symm τ (Finset.mem_univ τ)
      rw [this]
      exact hcusp ξ hξ x hx
    obtain ⟨k, hk⟩ := hfreq _ hp0
    have e : 2 * (N : ℝ) * ∑ τ, ν τ = k := by
      rw [← hk, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp
      ring
    have hk0 : (0 : ℝ) < k := by rw [← e]; positivity
    have hk1 : (1 : ℝ) ≤ k := by
      have : 0 < k := by exact_mod_cast hk0
      exact_mod_cast this
    rw [hc', div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨K, hK⟩ := FrequencySumBounds.freq_sum_bound X la (2 * Real.pi) (by positivity)
  have hK0 : 0 ≤ K := by
    have := hK ∅ (by simp)
    simpa using this
  obtain ⟨δ0, hδ0, hiso⟩ := IsotropicThreshold.iso_threshold X
  obtain ⟨M, hM⟩ := rpow_mul_exp_neg_le (A / 2) (Real.pi * c') (by positivity) (by positivity)
  set ε : ℝ := min (δ0 / 2) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  refine ⟨max (max |C| (|C| * Real.sqrt ε ^ (-A)))
    (|Cη| * M * Real.exp (2 * Real.pi * c') * K), fun x hx => ?_⟩
  have hla0 : 0 ≤ X.firstMinimumSq x := MinimumGrowthBounds.minimumSq_nonneg X hx
  have hl0 : 0 ≤ X.la1 x ^ (-A) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hmod' : X.pnorm la P x ≤ |C| * X.la1 x ^ (-A) :=
    (hmod x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hl0)
  have hnf0 : 0 < X.nfac la x := MinimumGrowthBounds.nfac_pos X la hx
  have hpn : X.pnorm la P x = ‖P x‖ * X.nfac la x := rfl
  rcases lt_or_ge (X.firstMinimumSq x) ε with hsmall | hbig
  · rcases eq_or_lt_of_le hla0 with h0 | hpos
    · refine le_max_of_le_left (le_max_of_le_left (hmod'.trans ?_))
      have : X.la1 x = 0 := by unfold Data.la1; rw [← h0, Real.sqrt_zero]
      rw [this]
      exact mul_le_of_le_one_right (abs_nonneg C) (Real.zero_rpow_le_one _)
    refine le_max_of_le_right ?_
    set L := X.firstMinimumSq x with hL
    have hTne : {t | ∃ v ∈ X.Λ, v ≠ 0 ∧ t = ∑ τ, X.c τ * X.maj x τ (Data.emb τ.1 v)}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have : L = 0 := by
        show sInf {t | ∃ v ∈ X.Λ, v ≠ 0 ∧ t = ∑ τ, X.c τ * X.maj x τ (Data.emb τ.1 v)} = 0
        rw [hempty, Real.sInf_empty]
      linarith
    have hlt : sInf {t | ∃ v ∈ X.Λ, v ≠ 0 ∧ t = ∑ τ, X.c τ * X.maj x τ (Data.emb τ.1 v)} < 2 * L := by
      show L < 2 * L
      linarith
    obtain ⟨t, ⟨v, hvΛ, hv0, rfl⟩, ht⟩ := exists_lt_of_csInf_lt hTne hlt
    have hεδ : ε ≤ δ0 / 2 := min_le_left _ _
    have hε1 : ε ≤ 1 / 2 := min_le_right _ _
    have hvv : herm X.Gm v v = 0 := hiso x hx v hvΛ (by linarith)
    have hξ : X.IsIso v := ⟨hvΛ, hvv, hv0⟩
    have hterm : ∀ τ, X.c τ * X.maj x τ (Data.emb τ.1 v) ≤
        ∑ τ', X.c τ' * X.maj x τ' (Data.emb τ'.1 v) := fun τ =>
      Finset.single_le_sum (f := fun τ' : X.Ψ => X.c τ' * X.maj x τ' (Data.emb τ'.1 v))
        (fun τ' _ => mul_nonneg (IsotropicThreshold.c_pos X τ').le (MajorantOperators.maj_nonneg hx τ' _))
        (Finset.mem_univ τ)
    have htpos : ∀ τ, 0 < X.c τ * X.maj x τ (Data.emb τ.1 v) := fun τ =>
      mul_pos (IsotropicThreshold.c_pos X τ) (X.maj_pos hx τ (emb_ne_zero τ.1 hv0))
    have hcond : ∀ τ, X.c τ * X.maj x τ (Data.emb τ.1 v) ≤ 1 := fun τ => by
      have := hterm τ
      linarith
    set t0 : ℝ := 1 / (2 * L) with ht0
    have ht01 : 1 ≤ t0 := by
      rw [ht0, le_div_iff₀ (by positivity)]
      linarith
    have htt : ∀ τ, t0 ≤ X.tt v x τ := by
      intro τ
      show t0 ≤ 1 / (X.c τ * X.maj x τ (Data.emb τ.1 v))
      rw [ht0]
      exact one_div_le_one_div_of_le (htpos τ) (by have := hterm τ; linarith)
    have hsum : HasSum (fun ν => X.fj la v ν P x) (P x) := by
      have h := m3bExp_holds r X la P hsec v hξ x hx 0 (by rw [EmbeddingHermitianPairs.flow_zero]; exact hx)
      simpa [EmbeddingHermitianPairs.flow_zero] using h
    have hpow : X.la1 x ^ (-A) * Real.exp (-2 * Real.pi * t0 * c') ≤ M := by
      have h1 : X.la1 x ^ (-A) = L⁻¹ ^ (A / 2) := by
        show Real.sqrt L ^ (-A) = _
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le, Real.inv_rpow hpos.le,
          ← Real.rpow_neg hpos.le]
        congr 1
        ring
      have h2 : -2 * Real.pi * t0 * c' = -(Real.pi * c') * L⁻¹ := by
        rw [ht0]
        field_simp
      rw [h1, h2]
      exact hM _ (by positivity)
    have hM0 : 0 ≤ M := le_trans (by positivity) hpow
    set D : ℝ := |Cη| * M * Real.exp (2 * Real.pi * c') with hD
    have hD0 : 0 ≤ D := by positivity
    have hterm_bd : ∀ ν, X.fj la v ν P x ≠ 0 → ‖X.fj la v ν P x‖ * X.nfac la x ≤
        D * Real.exp (-(2 * Real.pi) * ∑ τ, ν τ) := by
      intro ν hne
      obtain ⟨⟨hν0, -⟩, hνc⟩ := hsupp v hξ x hx ν hne
      have h1 := hCη v hξ ν x hx hcond
      have hA : t0 * ∑ τ, ν τ ≤ ∑ τ, ν τ * X.tt v x τ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (htt τ) (hν0 τ)
      have hB : t0 * c' + (∑ τ, ν τ) - c' ≤ ∑ τ, ν τ * X.tt v x τ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht01) (sub_nonneg.mpr hνc)]
      have hexp : Real.exp (-4 * Real.pi * (1 - 1 / 2) * ∑ τ, ν τ * X.tt v x τ) ≤
          Real.exp (-2 * Real.pi * t0 * c') * Real.exp (2 * Real.pi * c') *
            Real.exp (-(2 * Real.pi) * ∑ τ, ν τ) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [Real.pi_pos]
      calc ‖X.fj la v ν P x‖ * X.nfac la x
          ≤ Cη * X.la1 x ^ (-A) *
              Real.exp (-4 * Real.pi * (1 - 1 / 2) * ∑ τ, ν τ * X.tt v x τ) := h1
        _ ≤ |Cη| * X.la1 x ^ (-A) * (Real.exp (-2 * Real.pi * t0 * c') *
              Real.exp (2 * Real.pi * c') * Real.exp (-(2 * Real.pi) * ∑ τ, ν τ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hl0) hexp (Real.exp_pos _).le
              (by positivity)
        _ = |Cη| * (X.la1 x ^ (-A) * Real.exp (-2 * Real.pi * t0 * c')) *
              Real.exp (2 * Real.pi * c') * Real.exp (-(2 * Real.pi) * ∑ τ, ν τ) := by ring
        _ ≤ _ := by rw [hD]; gcongr
    have hfs : ∀ F : Finset (X.Ψ → ℝ), ∑ ν ∈ F, ‖X.fj la v ν P x‖ * X.nfac la x ≤ D * K := by
      intro F
      rw [← Finset.sum_filter_of_ne (p := fun ν => X.fj la v ν P x ≠ 0) (fun ν _ hfν => by
        intro hfj
        apply hfν
        rw [hfj, norm_zero, zero_mul])]
      calc ∑ ν ∈ F.filter (fun ν => X.fj la v ν P x ≠ 0), ‖X.fj la v ν P x‖ * X.nfac la x
          ≤ ∑ ν ∈ F.filter (fun ν => X.fj la v ν P x ≠ 0),
              D * Real.exp (-(2 * Real.pi) * ∑ τ, ν τ) :=
            Finset.sum_le_sum fun ν hν => hterm_bd ν (Finset.mem_filter.mp hν).2
        _ = D * ∑ ν ∈ F.filter (fun ν => X.fj la v ν P x ≠ 0),
              Real.exp (-(2 * Real.pi) * ∑ τ, ν τ) := by
            rw [Finset.mul_sum]
        _ ≤ D * K := by
            apply mul_le_mul_of_nonneg_left _ hD0
            exact hK _ fun ν hν => (hsupp v hξ x hx ν (Finset.mem_filter.mp hν).2).1
    have hne' := hnf0.ne'
    have hsf : Summable (fun ν => ‖X.fj la v ν P x‖ * X.nfac la x) :=
      summable_of_sum_le (fun ν => by positivity) hfs
    have hsn : Summable (fun ν => ‖X.fj la v ν P x‖) :=
      (hsf.div_const (X.nfac la x)).congr (fun ν => by field_simp)
    calc X.pnorm la P x = ‖∑' ν, X.fj la v ν P x‖ * X.nfac la x := by rw [hsum.tsum_eq, hpn]
      _ ≤ (∑' ν, ‖X.fj la v ν P x‖) * X.nfac la x :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hsn) hnf0.le
      _ = ∑' ν, ‖X.fj la v ν P x‖ * X.nfac la x := tsum_mul_right.symm
      _ ≤ D * K := Real.tsum_le_of_sum_le (fun ν => by positivity) hfs
  · refine le_max_of_le_left (le_max_of_le_right (hmod'.trans ?_))
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
    exact Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hε0) (Real.sqrt_le_sqrt hbig)
      (by linarith)
end GlobalTheory.FJZero
