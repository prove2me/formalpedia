-- Prove2me | solution 1 for GlobalTheory.OmPhiInt.intOff_omPhi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:50:01.835094+00:00
-- url     : https://prove2.me/submissions/2557efeb-611e-49fc-b6d5-b2975d3f1624

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_4b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCoprimeMulIsIntegral
import Definitions.hex_79.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainLocalDataIntegralOffLevels
import Definitions.hex_2b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAwayFromMovedLocalDatum
import Theorems.hex_dd.hex_48.Thm_P2M_GlobalTheory_OmPhiInt_intOff_zpow__5cbcdd8dd35a
import Theorems.hex_10.hex_c7.Thm_GlobalTheory_OmPhiInt_intOff_of_sq_nat
import Theorems.hex_41.hex_9c.Thm_GlobalTheory_OmPhiInt_one_lt_qOf
import Theorems.hex_2d.hex_2f.Thm_GlobalTheory_OmPhiInt_unitV_intOff
import Theorems.hex_38.hex_c4.Thm_GlobalTheory_OmPhiInt_locChar_intOff
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_ca.hex_b1.Thm_Formalism_L2_Ker_IntOff_inv_nat
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_0a.hex_26.Thm_GlobalTheory_CharVal_MaxV_mul
import Theorems.hex_e9.hex_21.Thm_GlobalTheory_KerTie_muq_intOff
import Theorems.hex_c4.hex_55.Thm_GlobalTheory_KerTie_sNum_qOf_rowSG
import Theorems.hex_05.hex_50.Thm_GlobalTheory_LastSteps_Good_mul
import Theorems.hex_41.hex_74.Thm_GlobalTheory_LastSteps_isUnit_det_of_stab
import Theorems.hex_de.hex_5f.Thm_GlobalTheory_LastSteps_locChar_unit
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_0c.hex_57.Thm_GlobalTheory_PhiRootVal_RootOrZero_mul
import Theorems.hex_e8.hex_f2.Thm_GlobalTheory_PhiRootVal_phi_intOff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.OmPhiInt
namespace GlobalTheory.OmPhiInt
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), (∀ j, ∃ e, Formalism.L2.Col.IsMu0 t.Ch t.seam.σ₀ e j (t.glob.mu0 j)) → (∀ (j : Fin D.R.m) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 t.X.E)), (∀ i, ((t.Pr.g i : ℕ) : 𝓞 t.X.E) ∉ v.asIdeal) → t.seam.σ₀ (t.Ch.muVal j v : t.X.K) = (((t.glob.mu0 j).val v : ℂˣ) : ℂ)) → ∀ u μ, (∀ k, D.host.g k ∉ Y.Qp μ) → ∀ (i : ℕ), i < D.R.m → ∀ (P : rowSG t.Pr t.sel (t.tup μ)) (hal : AutY t.X D.R i) (h : AutY t.X D.R (i + 1)), (P.1 ∈ t.Pr.vGs → hal ∈ stabL t.X.E _ (lamYat (Pr := t.Pr) i P.1) ∧ h ∈ stabL t.X.E _ (lamYat (Pr := t.Pr) (i + 1) P.1)) → ∀ x, IntOff (t.O u μ).S (t.seam.σ₀ (omPhi t.Ch t.sel (t.tup μ) (t.cst μ) i P hal h x)) := by
  intro D L hT Gi Gl K Y cX ex t hmu0 hval u μ hQg i hi P hal h hstab x
  have hok := (t.idx_ok μ).cst_ok
  have hS : SNum (t.O u μ).S (Formalism.L2.Col.qOf P.1) := GlobalTheory.KerTie.sNum_qOf_rowSG D L hT Gi Gl K Y cX ex t u μ P
  have hs2 : (t.seam.σ₀ ((t.cst μ).sq P)) ^ 2 = ((Formalism.L2.Col.qOf P.1 : ℕ) : ℂ) := by
    rw [← map_pow, hok.sq_sq P, map_natCast]
  have hs0 : t.seam.σ₀ ((t.cst μ).sq P) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hs2
    have := one_lt_qOf P.1
    have h1 : ((Formalism.L2.Col.qOf P.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact h1 hs2.symm
  have hsq : IntOff (t.O u μ).S (t.seam.σ₀ ((t.cst μ).sq P)) := intOff_of_sq_nat hs2
  have hsq' : IntOff (t.O u μ).S (t.seam.σ₀ ((t.cst μ).sq P))⁻¹ := by
    have e : (t.seam.σ₀ ((t.cst μ).sq P))⁻¹ = t.seam.σ₀ ((t.cst μ).sq P) * (((Formalism.L2.Col.qOf P.1 : ℕ) : ℂ))⁻¹ := by
      rw [← hs2, pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
    rw [e]
    exact hsq.mul (IntOff.inv_nat hS)
  have hmu : ∀ a : t.X.E, (P.1 ∈ t.Pr.vGs → IsUnit (redP P.1 a)) →
      IntOff (t.O u μ).S (t.seam.σ₀ (Formalism.L2.Col.muAt t.Ch t.sel (t.tup μ) (t.cst μ) i P a)) ∧
        IntOff (t.O u μ).S (t.seam.σ₀ (Formalism.L2.Col.muAt t.Ch t.sel (t.tup μ) (t.cst μ) i P a))⁻¹ := by
    intro a ha
    unfold Formalism.L2.Col.muAt
    by_cases hP : P.1 ∈ t.Pr.vGs
    · rw [GlobalTheory.LastSteps.locChar_unit _ _ (ha hP)]
      exact unitV_intOff _ _ _
    · obtain ⟨h1, h2⟩ := GlobalTheory.KerTie.muq_intOff D L hT Gi Gl K Y cX ex t hmu0 hval u μ hQg i hi P hP
      rw [map_inv₀] at h2
      exact locChar_intOff _ _ _ _ h1 h2
  have hPhi := (GlobalTheory.PhiRootVal.phi_intOff D L hT Gi Gl K Y cX ex t u μ P.1).1 i
  have hA := hmu ((LinearEquiv.det hal : t.X.Eˣ) : t.X.E) fun hP => GlobalTheory.LastSteps.isUnit_det_of_stab (hstab hP).1
  have hB := hmu ((LinearEquiv.det h : t.X.Eˣ) : t.X.E) fun hP => GlobalTheory.LastSteps.isUnit_det_of_stab (hstab hP).2
  unfold Formalism.L2.Col.omPhi Loc.om
  rw [map_mul, map_mul, map_mul, map_mul, map_inv₀, map_zpow₀, map_zpow₀]
  exact (((hA.1.mul hB.2).mul (intOff_zpow' hsq hsq' _)).mul (intOff_zpow' hsq hsq' _)).mul (hPhi _)
end GlobalTheory.OmPhiInt
