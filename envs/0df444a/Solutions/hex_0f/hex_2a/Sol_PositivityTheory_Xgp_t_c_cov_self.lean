-- Prove2me | solution 1 for PositivityTheory.Xgp.t_c_cov_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:17:32.017373+00:00
-- url     : https://prove2.me/submissions/a865b1c5-e112-4329-9604-6546b207c3ef

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_56.hex_0e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorSingle
import Definitions.hex_52.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirst
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Definitions.hex_55.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagFrameAtGoodPointStatement
import Definitions.hex_ab.hex_c2.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCCovSelf
import Theorems.hex_70.hex_9b.Thm_PositivityTheory_Xgp_c_cov_self_metric_self
import Theorems.hex_34.hex_1a.Thm_PositivityTheory_Xgp_c_cov_self_isImg_self
import Theorems.hex_f7.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_log_sub_orbit
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_refl
import Theorems.hex_6b.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_symm
import Theorems.hex_bb.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_trans
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_c0.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_PB_Realis_nonempty_base
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
namespace PositivityTheory.Xgp
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d), ∃ (Cv : FlagCover M M) (CR : CovReal FA Cv), Cv.deg = 1 ∧ (∀ p, CR.Re.ref p = FA.Re.ref (some p)) ∧ ∀ p t, CR.Re.line p t = FA.Re.line (some p) t := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n d BM FA
  have hJ : ∀ z, z ∉ mcPts FA.Re.J := fun z h => by
    rw [FA.J_top] at h
    simpa using h.2 1 trivial
  have hne : Nonempty FA.S.X := FA.Re.nonempty_base
  let ϖ : ((Σ k, ι k) → ℂ) → FA.S.X := fun z =>
    if h : ∃ x, SameOrbit (FA.Re.R.lift x x) z then FA.Re.π h.choose else hne.some
  have hϖ : ∀ z x, SameOrbit (FA.Re.R.lift x x) z → ϖ z = FA.Re.π x := by
    intro z x hx
    have h : ∃ x, SameOrbit (FA.Re.R.lift x x) z := ⟨x, hx⟩
    simp only [ϖ, dif_pos h]
    rw [FA.Re.R.inj _ x (hJ _) (Cj.sameOrbit_trans h.choose_spec (Cj.sameOrbit_symm hx))]
  have hinj : Function.Injective FA.Re.π := by
    intro x x' hx
    have h1 := FA.Re.degree.2.2.2.2.1 (FA.Re.π x') (by rw [FA.br_empty]; exact Set.notMem_empty _)
    rw [FA.deg_one, Set.ncard_eq_one] at h1
    obtain ⟨a, ha⟩ := h1
    have m1 : x ∈ FA.Re.π ⁻¹' {FA.Re.π x'} := hx
    have m2 : x' ∈ FA.Re.π ⁻¹' {FA.Re.π x'} := rfl
    rw [ha] at m1 m2
    exact m1.trans m2.symm
  have hdeg : (PositivityTheory.Xgp.c_cov_self.idCover M).deg = 1 := IntermediateField.relfinrank_self _
  refine ⟨PositivityTheory.Xgp.c_cov_self.idCover M,
    { Re := FA.Re.comap some
      deg_eq := FA.deg_one.trans hdeg.symm
      ref_deg := fun p => congrArg HermLine.a (FA.ref_some p)
      step := FA.step
      ϖ := ϖ
      ϖ_torus := ?_
      π_eq := fun x => (hϖ _ x (Cj.sameOrbit_refl _)).symm
      line_pt := ?_
      flags := ?_
      metric := ?_ }, hdeg, fun _ => rfl, fun _ _ => rfl⟩
  · intro z z' hz ho
    obtain ⟨x, hx⟩ := FA.Re.R.surj z hz (hJ z)
    rw [hϖ z x hx, hϖ z' x (Cj.sameOrbit_trans hx (Cj.sameOrbit_symm ho))]
  · intro p t h0 h1 z hz
    obtain ⟨x, hx⟩ := FA.Re.R.surj z hz (hJ z)
    have e1 := FA.Re.line_eq (some p) t h0 h1 x
    have e2 := Cj.log_sub_orbit _ _ (FA.Re.line_deg (some p) t) hz.1 hx
    rw [hϖ z x hx]
    show Real.log ((FA.Re.line (some p) t).h z) = Real.log ((FA.Re.ref (some p)).h z) + _
    linarith
  · intro z hz F' F h' h g' g H hH x₀ hx₀
    obtain ⟨x, hx⟩ := FA.Re.R.surj z hz (hJ z)
    rw [hϖ z x hx] at hx₀
    obtain rfl := hinj hx₀
    obtain ⟨z₀, o1, o2, fl⟩ := PositivityTheory.Xgp.c_cov_self.isImg_self M z hz F' F h' h g' g H hH
    exact ⟨z₀, Cj.sameOrbit_trans o1 (Cj.sameOrbit_symm hx), o2, fl⟩
  · intro z hz z₀ _ F' F h' h g' g ho p H hH _ e' e
    have := PositivityTheory.Xgp.c_cov_self.metric_self M z hz z₀ F' F h' h g' g ho p H hH e' e
    rw [← FA.ref_some p] at this
    rw [← FA.ref_some p]
    exact this
end PositivityTheory.Xgp
