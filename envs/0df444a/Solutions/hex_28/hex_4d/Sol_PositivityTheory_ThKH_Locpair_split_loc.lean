-- Prove2me | solution 1 for PositivityTheory.ThKH.Locpair.split_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:48:03.608761+00:00
-- url     : https://prove2.me/submissions/5e0484c4-8a92-4c2d-998d-f71296eae430

import Definitions.hex_fb.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairRep
import Definitions.hex_ea.hex_9e.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locpair
import Theorems.hex_65.hex_cc.Thm_PositivityTheory_ThKH_Locpair_acts_rho
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a5.hex_80.Thm_GlobalTheory_AutFunCounterexample_tens_inj
import Theorems.hex_fe.hex_91.Thm_GlobalTheory_CompanionTheory_AdelicHeis_schr_mem_and_thetaSum
import Theorems.hex_01.hex_8c.Thm_GlobalTheory_CompanionTheory_FinHeis_Implements_comp
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_EmbChart_compFin_tensAt
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_ed.hex_2d.Thm_GlobalTheory_EmbChart_tensAt_mul_right
import Theorems.hex_fe.hex_ce.Thm_GlobalTheory_EmbChart_tensAt_tmul
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_aa.hex_06.Thm_GlobalTheory_StdFrames_exists_base
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_af.hex_a9.Thm_PositivityTheory_ThKH_Locpair_at_up
import Theorems.hex_f8.hex_ce.Thm_PositivityTheory_ThKH_Locpair_liftU_val
import Theorems.hex_d8.hex_c1.Thm_PositivityTheory_ThKH_Locpair_std_ne
import Theorems.hex_e0.hex_4d.Thm_PositivityTheory_ThKH_Locpair_tens_inj
import Theorems.hex_e3.hex_aa.Thm_PositivityTheory_ThKH_Locrep_eq_of_acts
import Theorems.hex_97.hex_1e.Thm_PositivityTheory_ThKH_Locrep_exists_base
import Theorems.hex_10.hex_7c.Thm_PositivityTheory_ThKH_Locrep_res_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locpair
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK PositivityTheory.ThKH.Locrep
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right tensAt tensAt_tmul compFin_tensAt tensAt_mul_right)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {α β κ ν : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] [Fintype ν] [DecidableEq ν]
  {ψ : AddChar (AF F) ℂ} {JA : Matrix α α (AE F E)} {JB : Matrix β β (AE F E)} {JAv : Matrix α α (Ev E v)}
  {JBv : Matrix β β (Ev E v)} {co : Darboux (symp (R := AF F) (cA σ) (-1) JA JB) κ}
  {dv : Darboux (symp (R := Fv F v) (cV σ v) (-1) JAv JBv) κ}
variable [LocallyCompactSpace (Fv F v)] {om : UG (cA σ) JB →* Module.End ℂ ((κ → AF F) → ℂ)}
  {omv : UG (cV σ v) JBv →* Module.End ℂ ((κ → Fv F v) → ℂ)}
omit [DecidableEq α]
namespace PositivityTheory.ThKH.Locpair
theorem _root_.solution (hψ : IsStd ψ) (hB : JB.map (compFin F E v) = JBv) (h : IsLocD co dv)
    (hs : IsSplitting (adeleClass F) ψ co (actB (cA σ)) om) (ho : IsLocOm v (om.comp (liftU hB)) omv) :
    IsSplitting (sbClass (Fv F v)) (GlobalTheory.VacAny.psiV ψ v) dv (actB (cV σ v)) omv := by
  refine ⟨fun g φ hφ => (ho g φ hφ).1, fun g w φ hφ => ?_, fun _ _ _ => Set.mem_univ _⟩
  obtain ⟨r₀, x₀, h₀, h₁⟩ := exists_base κ v
  have hH := (GlobalTheory.CompanionTheory.AdelicHeis.schr_mem_and_thetaSum F κ ψ hψ.1 (std_ne hψ v) hψ.2.1).1
  have a1 := acts_rho h ψ (at_up v w) φ r₀ (h₀ φ hφ)
  rw [comp_up] at a1
  have m1 : dv.rho (GlobalTheory.VacAny.psiV ψ v) w φ ∈ SB _ := by
    have e := eq_of_acts v h₁ (h₀ φ hφ) (acts_rho h ψ (at_up v w) φ)
    rw [comp_up] at e
    rw [e]
    exact res_mem v x₀ (hH _ _ (h₀ φ hφ).2)
  have hat : At (evFin F v) (actB (cA σ) (liftU hB g) (w.map (tensAt E v))) := fun a ha => by
    rw [actB, ← Matrix.smul_mul, at_up v w a ha, Matrix.zero_mul]
  have a2 := acts_rho h ψ hat (omv g φ) r₀ (h₀ _ (ho g φ hφ).1)
  rw [show (actB (cA σ) (liftU hB g) (w.map (tensAt E v))).map (compFin F E v) = actB (cV σ v) g w by
    rw [actB, Matrix.map_mul, comp_up, Matrix.transpose_map, liftU_val, comp_liftM, actB]] at a2
  refine tens_inj (h₀ φ hφ).1 h₁ ?_
  rw [← a2, ← (ho g φ hφ).2 r₀ (h₀ φ hφ), ← (ho g _ m1).2 r₀ (h₀ _ m1), ← a1]
  exact hs.impl _ _ _ (h₀ φ hφ).2
end PositivityTheory.ThKH.Locpair
