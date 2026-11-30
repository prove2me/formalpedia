-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_range_le_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:18:16.916715+00:00
-- url     : https://prove2.me/submissions/3af5b05e-0046-4350-a27d-41eb162fd5b8

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1a.hex_e1.Thm_Formalism_HermitianLatticeCounting_Final_S7_kernelBound
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hK : X.KernelDiag) (T : X.L2 →L[ℂ] X.L2) (hT : X.IsOp T)
    (hP : IsStarProjection T) [FiniteDimensional ℂ (X.rg T)] (Fv : X.L2) (hFv : Fv ∈ X.rg T) :
    ∀ᵐ y ∂X.μ, Summable (fun γ : X.I.GFset => X.φ (y⁻¹ * (γ : X.I.GA) * y)) ∧
      ‖(Fv : X.I.GA → ℂ) y‖ ^ 2 ≤ (∫ z, ‖(Fv : X.I.GA → ℂ) z‖ ^ 2 ∂X.μ) * (X.kerD y).re := by
  classical
  set F := stdOrthonormalBasis ℂ (X.rg T) with hF
  set Fn : Fin (Module.finrank ℂ (X.rg T)) → X.I.GA → ℂ := fun w => (((F w : X.rg T) : X.L2) : X.I.GA → ℂ) with hFn
  set c : Fin (Module.finrank ℂ (X.rg T)) → ℂ := fun w => F.repr ⟨Fv, hFv⟩ w with hc
  have horth : ∀ w w', (∫ x, star (Fn w x) * Fn w' x ∂X.μ) = if w = w' then 1 else 0 := by
    intro w w'
    have h1 := orthonormal_iff_ite.1 F.orthonormal w w'
    rw [Submodule.coe_inner, MeasureTheory.L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hFn, RCLike.inner_apply]
    rw [mul_comm]
    rfl
  have hmem : ∀ w, MemLp (Fn w) 2 X.μ := fun w => Lp.memLp _
  have hsum : Fv = ∑ w, c w • ((F w : X.rg T) : X.L2) := by
    have h := F.sum_repr ⟨Fv, hFv⟩
    have h2 := congrArg (fun z : X.rg T => (z : X.L2)) h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm
  have hae : (Fv : X.I.GA → ℂ) =ᵐ[X.μ] fun y => ∑ w, c w * Fn w y := by
    have h1 : (Fv : X.I.GA → ℂ) =ᵐ[X.μ] ((∑ w, c w • ((F w : X.rg T) : X.L2) : X.L2) : X.I.GA → ℂ) := by
      rw [← hsum]
    refine h1.trans ((Lp.coeFn_finsetSum _ _).trans ?_)
    have h3 : ∀ w, ((c w • ((F w : X.rg T) : X.L2) : X.L2) : X.I.GA → ℂ) =ᵐ[X.μ] fun y => c w * Fn w y :=
      fun w => Lp.coeFn_smul _ _
    have h4 : ∀ᵐ y ∂X.μ, ∀ w, ((c w • ((F w : X.rg T) : X.L2) : X.L2) : X.I.GA → ℂ) y = c w * Fn w y :=
      ae_all_iff.2 h3
    filter_upwards [h4] with y hy
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun w _ => hy w
  have hint : ∫ z, ‖(Fv : X.I.GA → ℂ) z‖ ^ 2 ∂X.μ = ∫ z, ‖∑ w, c w * Fn w z‖ ^ 2 ∂X.μ :=
    integral_congr_ae (hae.mono fun z hz => by beta_reduce; rw [hz])
  filter_upwards [hae, hK T hT hP _ F] with y hy hy2
  refine ⟨hy2.1, ?_⟩
  rw [hy, hint, hy2.2, Complex.ofReal_re]
  exact Formalism.HermitianLatticeCounting.Final.S7.kernelBound X.I.GA _ X.μ Fn c hmem horth y
end Formalism.MainNotions.LeviCoordinates
