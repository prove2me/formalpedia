-- Prove2me | solution 1 for GlobalTheory.SplitDualElt.exists_dual_elt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:23:59.769071+00:00
-- url     : https://prove2.me/submissions/86eba7c9-d2fa-474f-8647-87ad7595bef7

import Mathlib
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_8a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousTraceMul
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExists
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_dc.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNsmulMemStdHom
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SuppInd
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_c1.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalIntegralGL
import Definitions.hex_11.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDualElementStandardCharSplitPrime
import Theorems.hex_4c.hex_42.Thm_GlobalTheory_SplitDualElt_toEAf_lift
import Theorems.hex_e3.hex_be.Thm_GlobalTheory_SplitDualElt_eq_of_toEAf
import Theorems.hex_8b.hex_a4.Thm_GlobalTheory_SplitDualElt_infPart_sec
import Theorems.hex_f7.hex_86.Thm_GlobalTheory_SplitDualElt_comp_sec
import Theorems.hex_5a.hex_ce.Thm_GlobalTheory_SplitDualElt_sec_comp
import Theorems.hex_62.hex_27.Thm_GlobalTheory_SplitDualElt_val_lt_one
import Theorems.hex_ec.hex_33.Thm_GlobalTheory_SplitDualElt_trace_generator_split_section
import Theorems.hex_60.hex_72.Thm_GlobalTheory_SplitDualElt_exists_edge
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_10.hex_11.Thm_GlobalTheory_Core_Rk_SplitPsi_continuous_trace_mul
import Theorems.hex_e0.hex_d7.Thm_GlobalTheory_DualPairCompare_embedding_xi_zero_ne_zero
import Theorems.hex_fe.hex_8e.Thm_GlobalTheory_FinPl_SplitPoint_continuous_sec
import Theorems.hex_b1.hex_22.Thm_GlobalTheory_FinPl_SplitPoint_sec_apply
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_IdemModTwo_isSplitIdem_iff
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_7d.hex_e0.Thm_GlobalTheory_StdCharLocal_psiV_ne_one
import Theorems.hex_06.hex_22.Thm_GlobalTheory_WeilTieCompare_isSplitIdem_iff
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
open Classical
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.SplitDualElt
open GlobalTheory.IdemModTwo GlobalTheory.SplitChart
set_option maxHeartbeats 1000000
namespace GlobalTheory.SplitDualElt
theorem _root_.solution : ∀ {D : D7} (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (e₁ : AE D) (PP : Pl D.host.E), Formalism.L2.NTheta.IsIdemAt e₁ PP → ∃ c : Datum.EAf D, (∀ Z : AE D, infPart D Z = 0 → ∀ r : Formalism.L2.Herm.intAf D.host.F D.host.E, resS D.host.F PP r = 0 → toEAf D Z = c * r → ψ (Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 * Z)) = 1) ∧ (∀ Z : AE D, infPart D Z = 0 → toEAf D Z = c → ψ (Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 * Z)) ≠ 1) := by
  intro D ψ hψ e PP hI
  obtain ⟨v, he⟩ := (isSplitIdem_iff e).1 hI.1
  let T : AE D →+ AF D.host.F :=
    (Algebra.trace (AF D.host.F) (AE D)).toAddMonoidHom.comp (AddMonoidHom.mulLeft (incA D D.host.xi0))
  let χ : AddChar (Fv D.host.F v) ℂ := ψ.compAddMonoidHom (T.comp (GlobalTheory.FinPl.SplitPoint.sec D v e))
  have hχa : ∀ a, χ a = ψ (Algebra.trace (AF D.host.F) (AE D) (incA D D.host.xi0 * GlobalTheory.FinPl.SplitPoint.sec D v e a)) :=
    fun a => rfl
  have hχ : Continuous χ :=
    hψ.1.1.comp ((GlobalTheory.Core.Rk.SplitPsi.continuous_trace_mul D (incA D D.host.xi0)).comp
      GlobalTheory.FinPl.SplitPoint.continuous_sec)
  have hκ : comp he (incA D D.host.xi0) ≠ 0 := by
    intro h0
    have h1 : comp he (incA D D.host.xi0) * comp he (incA D D.host.xi0⁻¹) = 1 := by
      rw [← RingHom.map_mul, ← RingHom.map_mul, mul_inv_cancel₀ (GlobalTheory.DualPairCompare.embedding_xi_zero_ne_zero D), RingHom.map_one,
        RingHom.map_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hne : ∃ a, χ a ≠ 1 := by
    obtain ⟨y, hy⟩ := GlobalTheory.StdCharLocal.psiV_ne_one D ψ hψ v
    refine ⟨(comp he (incA D D.host.xi0))⁻¹ * y, ?_⟩
    rw [hχa, trace_generator_split_section he, mul_inv_cancel_left₀ hκ]
    exact hy
  obtain ⟨c₀, hc₀, hc₀m⟩ := exists_edge v χ hχ hne
  refine ⟨toEAf D (GlobalTheory.FinPl.SplitPoint.sec D v e c₀), ?_, ?_⟩
  · intro Z hZ r hr hZr
    have hZ' : Z = GlobalTheory.FinPl.SplitPoint.sec D v e c₀ * lift D (r : Formalism.IndefR.Datum.EAf D) :=
      eq_of_toEAf hZ (by rw [RingHom.map_mul, infPart_sec, zero_mul])
        (by rw [hZr, RingHom.map_mul, toEAf_lift])
    have heZ : e * Z = Z := by
      rw [hZ', GlobalTheory.FinPl.SplitPoint.sec_apply]
      generalize fj D (singleV D.host.F v c₀) = f
      generalize lift D (r : Formalism.IndefR.Datum.EAf D) = R
      rw [← mul_assoc, ← mul_assoc, mul_comm e f, mul_assoc f e e, he.1]
    have hsec : GlobalTheory.FinPl.SplitPoint.sec D v e (comp he Z) = Z := by
      rw [sec_comp he, heZ]
    have hcomp : comp he Z = c₀ * comp he (lift D (r : Formalism.IndefR.Datum.EAf D)) := by
      rw [hZ', RingHom.map_mul, comp_sec he]
    have h := hc₀m _ (val_lt_one PP hI he r hr)
    rw [← hcomp, hχa, hsec] at h
    exact h
  · intro Z hZ hZc
    have hZ' : Z = GlobalTheory.FinPl.SplitPoint.sec D v e c₀ := eq_of_toEAf hZ (infPart_sec c₀) hZc
    rw [hZ', ← hχa]
    exact hc₀
end GlobalTheory.SplitDualElt
