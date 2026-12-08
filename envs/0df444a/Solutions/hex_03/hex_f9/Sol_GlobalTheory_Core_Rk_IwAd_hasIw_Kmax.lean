-- Prove2me | solution 1 for GlobalTheory.Core.Rk.IwAd.hasIw_Kmax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:07:21.117804+00:00
-- url     : https://prove2.me/submissions/b48b8259-f8c7-4455-921e-ad8a3bfa67ef

import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabiliserFinitePlaceStatement
import Definitions.hex_10.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionIsotropicStabilizerArchimedeStatement
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilize
import Theorems.hex_b5.hex_52.Thm_GlobalTheory_Core_Rk_IwAd_exists_stab_proj_eq
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e9.hex_c3.Thm_GlobalTheory_AdelicU_eventually_proj_mem_stabLoc
import Theorems.hex_9d.hex_06.Thm_GlobalTheory_AdelicU_mem_infPts
import Theorems.hex_9a.hex_a6.Thm_GlobalTheory_AdelicU_mem_levelAll
import Theorems.hex_1a.hex_68.Thm_GlobalTheory_AutFunCompare_projFin_ofInf
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_01.hex_a0.Thm_GlobalTheory_T_iwasawa_decomposition_isotropicStabilizer_archimedean
import Theorems.hex_4b.hex_96.Thm_GlobalTheory_T_iwasawa_isotropic_stabiliser_finite_place
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IwAd
namespace GlobalTheory.Core.Rk.IwAd
theorem _root_.solution : ∀ (D : D7) (T T₀ : HSp D) (r : ℕ) (d : HypDec T T₀ r) (b : GL (Fin T.rank) (AE D)), (∀ v : FinPl D, (2 : 𝓞 D.host.F) ∈ v.asIdeal → Formalism.MainNotions.SchurIrreducible.IsSplit (E := D.host.E) v) → IsMaj T b → HasIw d (Kmax T b) := by
  intro D T T₀ r d b h2 hb h
  choose x k hx hk hxk using fun v => GlobalTheory.T.iwasawa_isotropic_stabiliser_finite_place D T T₀ r d h2 v (proj D.sp.cm.sig T.gram v h)
  have hS := Filter.eventually_cofinite.1 (eventually_proj_mem_stabLoc D.sp.cm.sig T.gram (frameLat T) h)
  obtain ⟨p, hp, e1, e2, e3⟩ := exists_stab_proj_eq d x hx hS.toFinset
  set h' := p⁻¹ * h with hh'
  have hfin : ∀ v, proj D.sp.cm.sig T.gram v h' ∈ stabLoc D.sp.cm.sig T.gram (frameLat T) v := fun v => by
    by_cases hv : v ∈ hS.toFinset
    · rw [hh', map_mul, map_inv, e1 v hv, hxk v, inv_mul_cancel_left]
      exact hk v
    · rw [hh', map_mul, map_inv, e2 v hv, inv_one, one_mul]
      exact not_not.1 fun h => hv (hS.mem_toFinset.2 h)
  set y := ofInf D.sp.cm.sig T.gram (projInf D.sp.cm.sig T.gram h') with hy
  have hyC : y ∈ GinfC T := mem_infPts.2 (projFin_ofInf _ _ _)
  obtain ⟨q, hq, k₁, hk₁, -, hyq⟩ := GlobalTheory.T.iwasawa_decomposition_isotropicStabilizer_archimedean D T T₀ r d b hb y hyC
  have hz : y⁻¹ * h' ∈ Kmax T b := by
    refine mem_levelAll.2 ⟨fun v => ?_, fun w => ?_⟩
    · rw [map_mul, map_inv, hy, proj_ofInf, inv_one, one_mul]
      exact hfin v
    · have : projArch D.sp.cm.sig T.gram w (y⁻¹ * h') = 1 := by
        rw [map_mul, map_inv, hy, projArch_ofInf, projInfArch_projInf, inv_mul_cancel]
      rw [this]
      exact one_mem _
  refine ⟨⟨p * q, mul_mem hp hq⟩, k₁ * (y⁻¹ * h'), mul_mem hk₁ hz, ?_⟩
  rw [Subgroup.coe_mk, hyq, hh']
  group
end GlobalTheory.Core.Rk.IwAd
