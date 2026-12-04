-- Prove2me | solution 1 for Formalism.L2.KerInert.beWInert_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:50.203303+00:00
-- url     : https://prove2.me/submissions/27d207bd-4003-4f37-b380-c90c21fcb175

import Definitions.hex_7c.hex_08.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBeW
import Definitions.hex_dc.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeW
import Definitions.hex_f0.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FirstGeometricConditionOfProperties
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_cd.hex_6c.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ConstantCoeffSubstOfZero
import Definitions.hex_ad.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_ChordEquation
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_90.hex_3f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeWInertOfSigma
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_01.hex_16.Thm_Formalism_MainNotions_Ext_CutA_beConjOfNorm_holds
import Theorems.hex_e4.hex_5b.Thm_Formalism_MainNotions_Ext_CutA_okpNorm_holds
import Theorems.hex_fa.hex_5f.Thm_Formalism_MainNotions_Ext_CutA_okpSwap_holds
import Theorems.hex_a8.hex_8c.Thm_Formalism_MainNotions_Ext_CutA_okpTrace_holds
import Theorems.hex_3c.hex_67.Thm_Formalism_MainNotions_Ext_CutA_okpTwoUnits2_holds
import Theorems.hex_05.hex_c3.Thm_Formalism_MainNotions_Ext_CutA_okpTwoUnits_holds
import Theorems.hex_65.hex_72.Thm_Formalism_MainNotions_Ext_CutA_okpTwo_holds
import Theorems.hex_a7.hex_30.Thm_Formalism_MainNotions_Ext_CutA_okpUnitsDense_holds
import Theorems.hex_95.hex_f1.Thm_Formalism_MainNotions_Ext_CutA_phNormClosed_holds
import Theorems.hex_4c.hex_42.Thm_Formalism_MainNotions_Ext_CutA_phNormOfUnits_holds
import Theorems.hex_f0.hex_0b.Thm_Formalism_MainNotions_Ext_addInt_holds
import Theorems.hex_49.hex_bd.Thm_Formalism_MainNotions_Ext_addPtW_holds
import Theorems.hex_4e.hex_7c.Thm_Formalism_MainNotions_Ext_coefWf_add
import Theorems.hex_5f.hex_ce.Thm_Formalism_MainNotions_Ext_coefWf_be
import Theorems.hex_76.hex_64.Thm_Formalism_MainNotions_Ext_endIntWG_holds
import Theorems.hex_93.hex_bb.Thm_Formalism_MainNotions_Ext_mulPtW_holds
import Theorems.hex_ff.hex_4a.Thm_Formalism_MainNotions_Ext_okpInert_holds
import Theorems.hex_73.hex_45.Thm_Formalism_MainNotions_Ext_okp_add
import Theorems.hex_2e.hex_45.Thm_Formalism_MainNotions_Ext_okp_mul
import Theorems.hex_bf.hex_23.Thm_Formalism_MainNotions_Ext_okp_swap
import Theorems.hex_08.hex_e5.Thm_Formalism_MainNotions_Ext_ptW_X
import Theorems.hex_8d.hex_bd.Thm_Formalism_MainNotions_Ext_simeqW_of
import Theorems.hex_e8.hex_c0.Thm_PI_ExpIntWProof_Key_Fx_add
import Theorems.hex_cb.hex_5c.Thm_PI_SZGW_hPh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA NumberField
namespace Formalism.L2.KerInert
theorem _root_.solution (hP : PhWAll) (hE : EndIntInert) (hB : BiaddInert) (hN : PhNormOKInert) : BeWInert := by
  intro D p _ cc δ g hA h5 hI hW
  have ok : g.Ok := hA.2.2.2.2
  have hp : p ≠ 2 := by omega
  have ha := addInt_holds D p cc δ g hA
  have he := hE D p cc δ g hA h5 hI hW
  have hb := hB D p cc δ g hA h5 hI hW
  have hn : ∀ α ∈ OKp D g.lam, Simeq (g.phAt (g.mulBy α.1 (Xv ())) : MvPowerSeries Unit ℂ_[p])
      (MvPowerSeries.C (α.1 * α.2) * g.phAt (Xv ())) := by
    refine phNormOfUnits_holds p g (OKp D g.lam) ok hp (okpTwo_holds D p g.lam) (okpSwap_holds D p g.lam)
      (fun α hα β hβ => okp_add D g.lam α β hα hβ) (fun α hα β hβ => okp_mul D g.lam α β hα hβ)
      he ha.1 (okpTrace_holds D p g.lam) (okpNorm_holds D p g.lam) (okpTwoUnits2_holds D p g.lam hp) hb.1 ?_
    intro α hα h1 h2
    have hc := okpUnitsDense_holds D p g.lam hp α hα h1 h2
    refine phNormClosed_holds p g _ ok ?_ ?_ α hc
    · rintro _ ⟨a, -, rfl⟩
      exact he _ (subset_closure ⟨a, rfl⟩)
    · rintro _ ⟨a, hcop, rfl⟩
      exact hN D p cc δ g hA h5 hI hW a hcop
  have hc : ∀ α ∈ OKp D g.lam, Simeq (g.be (g.mulBy α.1 (Xv 0)) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p])
      (g.be (Xv 0) (g.mulBy α.2 (Xv 1))) :=
    beConjOfNorm_holds p g (OKp D g.lam) ok (okpSwap_holds D p g.lam)
      (fun α hα β hβ => okp_add D g.lam α β hα hβ) he ha.1 (okpNorm_holds D p g.lam)
      (okpTwoUnits_holds D p g.lam hp) hn hb.1
  have heW : ∀ α ∈ OKp D g.lam, IntegralW (g.mulBy α.1 (Xv ()) : MvPowerSeries Unit ℂ_[p]) := by
    intro α hα
    have hO := okpInert_holds D p g.lam hp hI
    exact endIntWG_holds p g ok hW α (hO ▸ hα) (he α hα)
  have hPh : CoefWf g.ph := hP D p cc δ g hA h5 hI hW
  have hF := ha.2 hW
  have add' : ∀ {σ : Type} {a b : MvPowerSeries σ ℂ_[p]}, PtW a → PtW b → PtW (g.add a b) :=
    fun {σ a b} h1 h2 => addPtW_holds p g ok hF σ a b h1 h2
  have be' : ∀ {σ : Type} {a b : MvPowerSeries σ ℂ_[p]}, PtW a → PtW b → CoefWf (g.be a b) :=
    fun h1 h2 => coefWf_be addPtW_holds g ok hF hPh h1 h2
  refine ⟨be' (ptW_X 0) (ptW_X 1), ?_, ?_, ?_⟩
  · exact simeqW_of (be' (add' (ptW_X 0) (ptW_X 1)) (ptW_X 2))
      (coefWf_add (be' (ptW_X 0) (ptW_X 2)) (be' (ptW_X 1) (ptW_X 2))) hb.1
  · exact simeqW_of (be' (ptW_X 0) (add' (ptW_X 1) (ptW_X 2)))
      (coefWf_add (be' (ptW_X 0) (ptW_X 1)) (be' (ptW_X 0) (ptW_X 2))) hb.2
  · intro α hα
    have h1 := heW α hα
    have h2 := heW α.swap (okp_swap D g.lam α hα)
    exact simeqW_of (be' (mulPtW_holds p g ok α.1 h1 _ _ (ptW_X 0)) (ptW_X 1))
      (be' (ptW_X 0) (mulPtW_holds p g ok α.2 h2 _ _ (ptW_X 1))) (hc α hα)
end Formalism.L2.KerInert
