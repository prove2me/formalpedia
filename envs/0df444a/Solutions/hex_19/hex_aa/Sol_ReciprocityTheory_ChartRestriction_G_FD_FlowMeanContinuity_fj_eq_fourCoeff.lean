-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.FlowMeanContinuity.fj_eq_fourCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:24:24.116602+00:00
-- url     : https://prove2.me/submissions/83aada7f-8d7f-4fe2-bd4d-e2772a3c7a5c

import Definitions.hex_8a.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealEmbeddingCharacters
import Definitions.hex_e4.hex_07.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSum
import Definitions.hex_ad.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMeanContinuity
import Theorems.hex_2b.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMeanContinuity_mean_haar
import Theorems.hex_8c.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMeanContinuity_fjI_periodic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.FlowMeanContinuity
open NumberField Complex MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs
  ReciprocityTheory.ChartRestriction.G.FD.AdmissibleHermitianColumns ReciprocityTheory.ChartRestriction.G.FD.TransvectionPeriodicity ReciprocityTheory.ChartRestriction.G.FD.RealEmbeddingCharacters
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (la : Wt X.Ψ r)
namespace ReciprocityTheory.ChartRestriction.G.FD.FlowMeanContinuity
theorem _root_.solution (P : Frame X.Ψ r → ℂ) (hP : X.IsSec la P) {ξ : Fin r → E} (hξ : X.IsIso ξ)
    {x : Frame X.Ψ r} (hx : x ∈ X.dom) {n : ℕ} (ω : Module.Basis (Fin n) ℝ (X.Ψ → ℝ))
    (hω : Submodule.span ℤ (Set.range ω) = perL X la) (ν : X.Ψ → ℝ) (k : Fin n → ℤ)
    (hk : ∀ j, 2 * ∑ τ, ν τ * ω j τ = k j) :
    X.fj la ξ ν P x = ReciprocityTheory.L2DbarEstimates.Y.fourCoeff
      (fun t => P (X.flow ξ (fun τ => ∑ j, t j * (ω j τ : ℂ)) x)) 0 k := by
  classical

  have hper : X.periods la = (Submodule.span ℤ (Set.range ω)).toAddSubgroup := by
    rw [hω]
    rfl
  have hcond : ∀ p ∈ X.periods la, ∃ k' : ℤ, 2 * ∑ τ, ν τ * p τ = k' := by
    intro p hp
    rw [hper] at hp
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hp
    refine ⟨∑ j, c j * k j, ?_⟩
    have hc : ∀ τ, (∑ j, c j • ω j) τ = ∑ j, (c j : ℝ) * ω j τ := fun τ => by
      simp [Finset.sum_apply, zsmul_eq_mul]
    simp only [hc]
    push_cast
    simp only [← hk, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hF0 : IsAddFundamentalDomain (X.periods la) (ZSpan.fundamentalDomain ω) volume := by
    rw [hper]
    exact ZSpan.isAddFundamentalDomain ω volume
  have hex : ∃ D : Set (X.Ψ → ℝ), MeasurableSet D ∧ IsAddFundamentalDomain (X.periods la) D volume ∧
      0 < volume D ∧ volume D < ⊤ :=
    ⟨_, ZSpan.fundamentalDomain_measurableSet ω, hF0,
      pos_iff_ne_zero.mpr (ZSpan.measure_fundamentalDomain_ne_zero ω),
      (ZSpan.fundamentalDomain_isBounded ω).measure_lt_top⟩
  have hcount : ((X.periods la : Set (X.Ψ → ℝ))).Countable :=
    (Set.countable_range (fun c : Fin n → ℤ => ∑ j, c j • ω j)).mono fun p hp => by
      rw [hper] at hp
      exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp hp
  haveI : Countable (X.periods la) := hcount.to_subtype
  unfold Data.fj
  rw [if_pos hcond, dif_pos hex]
  obtain ⟨-, hD, -, -⟩ := hex.choose_spec
  show ((volume hex.choose).toReal : ℂ)⁻¹ * ∫ s in hex.choose, fjI X ξ ν P x s = _

  rw [hD.measure_eq hF0, hD.setIntegral_eq hF0 (f := fjI X ξ ν P x)
    (fun g s => fjI_periodic X la P hP hξ.1 hξ.2.1 ν hcond hx g g.2 s)]

  set T := ω.equivFunL.symm with hTdef
  haveI : (Measure.map T volume).IsAddHaarMeasure := T.isAddHaarMeasure_map volume
  rw [mean_haar volume (Measure.map T volume) (ZSpan.fundamentalDomain ω) (fjI X ξ ν P x)]
  have hmp : MeasurePreserving T volume (Measure.map T volume) :=
    T.continuous.measurable.measurePreserving volume
  have hemb : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
  rw [← hmp.setIntegral_preimage_emb hemb _ (ZSpan.fundamentalDomain ω),
    Measure.map_apply T.continuous.measurable (ZSpan.fundamentalDomain_measurableSet ω)]
  have hpre : T ⁻¹' ZSpan.fundamentalDomain ω = Set.univ.pi (fun _ : Fin n => Set.Ico (0 : ℝ) 1) := by
    ext t
    have hTt : T t = ω.equivFun.symm t := rfl
    have hrep : ∀ i, ω.repr (ω.equivFun.symm t) i = t i := fun i => by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [Set.mem_preimage, ZSpan.mem_fundamentalDomain, Set.mem_univ_pi, hTt]
    simp only [hrep]
  have hvol : volume (Set.univ.pi (fun _ : Fin n => Set.Ico (0 : ℝ) 1)) = 1 := by
    rw [Real.volume_pi_Ico]
    simp
  have hae : (Set.univ.pi fun _ : Fin n => Set.Ico (0 : ℝ) 1) =ᵐ[volume]
      (Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1) := by
    rw [MeasureTheory.volume_pi]
    exact Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm
  rw [hpre, hvol, ENNReal.toReal_one, Complex.ofReal_one, inv_one, one_mul,
    setIntegral_congr_set hae]
  unfold ReciprocityTheory.L2DbarEstimates.Y.fourCoeff
  congr 1
  funext t
  have hT : ∀ τ, (T t) τ = ∑ j, t j * ω j τ := fun τ => by
    rw [show T t = ω.equivFun.symm t from rfl, Module.Basis.equivFun_symm_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  have hk' : ∀ j, (k j : ℂ) = 2 * ∑ τ, (ν τ : ℂ) * (ω j τ : ℂ) := fun j => by
    have h2 := congrArg (fun r : ℝ => (r : ℂ)) (hk j)
    push_cast at h2
    exact h2.symm
  unfold fjI
  simp only [hT, Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, hk']
  push_cast
  congr 1
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end ReciprocityTheory.ChartRestriction.G.FD.FlowMeanContinuity
