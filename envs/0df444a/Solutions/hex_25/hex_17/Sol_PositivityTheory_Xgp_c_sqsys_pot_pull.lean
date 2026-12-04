-- Prove2me | solution 1 for PositivityTheory.Xgp.c_sqsys.pot_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:20:49.590753+00:00
-- url     : https://prove2.me/submissions/2b5052ca-d7ca-4239-ad99-5fbb968941c5

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_82.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapSquareSystemStatement
import Definitions.hex_b9.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticProjectionBijectiveStatement
import Definitions.hex_3e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlgebraicSquareBaseIntersection
import Definitions.hex_74.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ProjLineRankTwoPushforwardHypotheses
import Definitions.hex_66.hex_99.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCSwap
import Definitions.hex_34.hex_71.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCWSec
import Definitions.hex_34.hex_f4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_WCoZero
import Definitions.hex_f8.hex_1a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MapAevalInt
import Definitions.hex_08.hex_3a.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MapsToTwoFlagFramesOrthogonalOfIsometry
import Definitions.hex_d4.hex_51.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LognormOrbit
import Definitions.hex_f3.hex_12.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCSqsys
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_e1.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_PolyVal_add
import Theorems.hex_24.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_holoOn_comp
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_refl
import Theorems.hex_ce.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_comp_orbit
import Theorems.hex_c8.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_IsImg_orbit
import Theorems.hex_9d.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_add
import Theorems.hex_c3.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_comp_orbit
import Theorems.hex_d6.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_PB_FA_BlockPot_holoOn_comp
import Theorems.hex_f5.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_comp_orbit
import Theorems.hex_f2.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsFormQuot_add
import Theorems.hex_ea.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_SncProd_holoOn_comp
import Theorems.hex_ba.hex_45.Thm_GlobalTheory_T_flag_cover_arithmetic_first
import Theorems.hex_96.hex_e9.Thm_GlobalTheory_T_flag_cover_arithmetic_second
import Theorems.hex_e4.hex_19.Thm_GlobalTheory_T_log_resolution_map_locally_analytic
import Theorems.hex_1a.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_add_3c6070472861
import Theorems.hex_15.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_congr_d5bce3c2f1d6
import Theorems.hex_71.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_add_c719c188ed8b
import Theorems.hex_cc.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_lift_a77fb64b07a2
import Theorems.hex_d6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_add_865ac952e76e
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_Xgp_W_IsPt_comp
import Theorems.hex_81.hex_47.Thm_PositivityTheory_Xgp_c_sqsys_LocRe_comp
import Theorems.hex_2e.hex_d1.Thm_PositivityTheory_Xgp_c_sqsys_LocRe_congr
import Theorems.hex_26.hex_82.Thm_PositivityTheory_Xgp_c_sqsys_RelW_orbit
import Theorems.hex_3b.hex_4a.Thm_PositivityTheory_Xgp_c_sqsys_Sw_mem
import Theorems.hex_e9.hex_86.Thm_PositivityTheory_Xgp_c_sqsys_analytic_comp_idx
import Theorems.hex_59.hex_5a.Thm_PositivityTheory_Xgp_c_sqsys_continuous_comp_idx
import Theorems.hex_d1.hex_e2.Thm_PositivityTheory_Xgp_c_sqsys_holo_mono
import Theorems.hex_08.hex_84.Thm_PositivityTheory_Xgp_c_sqsys_pot_loc
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap PositivityTheory.Xgp.c_algsq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
variable {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j} {n d : ℕ} {BM : BaseMetric M n} {FA : FlagAn BM d}
  {Cv : FlagCover M' M}
namespace PositivityTheory.Xgp.c_sqsys
theorem _root_.solution (CR : CovReal FA Cv) (hy : IsArithVar (mCoordIdeal y) (d + 2))
    (hy' : IsArithVar (mCoordIdeal y') (d + 2)) {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
    {P J : Ideal (MRing ι₂)} {e : ℕ} (R : AnLogRes P J e) {κ : K' → K₂} {v : (Σ k, ι' k) → Σ k, ι₂ k}
    (hv : IsBlockMap κ v) (hP : ∀ z ∈ mcPts P, z ∘ v ∈ mcPts (mCoordIdeal y')) (g₀ : R.X → FA.Re.R.X)
    (hi : ∀ x, IsImg Cv (R.lift x x ∘ v) (FA.Re.R.lift (g₀ x) (g₀ x))) (p : Ψ × Fin N) (x : R.X) :
    LocRe R.A x fun u => Real.log ((CR.Re.ref p).h (R.lift x u ∘ v)) -
      (FA.S.th (some p)).φ (FA.Re.π (g₀ x)) (FA.Re.π (g₀ u)) := by
  have hg₀ : HoloMap R.A FA.Re.R.A g₀ := by
    refine GlobalTheory.T.log_resolution_map_locally_analytic _ _ _ _ _ _ _ _ _ _ FA.Re.R R g₀ FA.J_top fun x => ?_
    obtain ⟨V, f, hV, hzV, hf, hff⟩ := GlobalTheory.T.flag_cover_arithmetic_first K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv d hy hy' _
      (hP _ (R.mem x x (R.mem_U x)))
    refine ⟨(fun z => z ∘ v) ⁻¹' V, fun z => f (z ∘ v), hV.preimage (continuous_comp_idx v), hzV,
      fun z hz => (hf _ hz).comp (f := fun z => z ∘ v) (analytic_comp_idx v z), fun z' hz' x' hx' => ?_⟩
    exact GlobalTheory.T.flag_cover_arithmetic_second K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv d hy hy' _ (hP _ hz'.2) _ _ (hff _ ⟨hz'.1, hP _ hz'.2⟩).2
      ((hi x').orbit (FibreCount.comp_orbit hv hx') (Cj.sameOrbit_refl _))
  have hW : IsOpen (R.U x ∩ g₀ ⁻¹' FA.Re.R.U (g₀ x)) := (R.isOpen_U x).inter ((FA.Re.R.isOpen_U _).preimage hg₀.1)
  have L1 := pot_loc CR hy hy' (A := R.A) hW ⟨R.mem_U x, FA.Re.R.mem_U _⟩ (Z := fun u => R.lift x u ∘ v)
    (fun q => holo_mono (R.holo x (v q)) Set.inter_subset_left) (fun u hu => hP _ (R.mem x u hu.1))
    (Y := fun u => FA.Re.R.lift (g₀ x) (g₀ u))
    (fun q => holo_mono (GlobalTheory.CompanionTheory.Ar.PB.FA.BlockPot.holoOn_comp hg₀ (FA.Re.R.holo (g₀ x) q)) Set.inter_subset_right)
    (fun u hu => (FA.Re.R.mem _ _ hu.2).1)
    (fun u hu => (hi u).orbit (FibreCount.comp_orbit hv (R.compat x u u ⟨hu.1, R.mem_U u⟩))
      (FA.Re.R.compat _ _ _ ⟨hu.2, FA.Re.R.mem_U _⟩)) p
  have L2 : LocRe FA.Re.R.A (g₀ x) fun u => Real.log ((fsHerm ι (M.dy p)).h (FA.Re.R.lift (g₀ x) u)) -
      (FA.S.th (some p)).φ (FA.Re.π (g₀ x)) (FA.Re.π u) := by
    have := FA.Re.ref_pot (some p) (g₀ x) trivial
    rw [FA.ref_some] at this
    exact this
  exact (L1.add (L2.comp hg₀)).congr isOpen_univ trivial fun u _ => by ring
end PositivityTheory.Xgp.c_sqsys
