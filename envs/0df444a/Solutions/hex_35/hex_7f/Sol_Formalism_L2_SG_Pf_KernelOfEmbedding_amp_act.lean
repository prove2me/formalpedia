-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KernelOfEmbedding.amp_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:27:58.899468+00:00
-- url     : https://prove2.me/submissions/057cd7c1-5f09-459a-8127-bf80a2223ef1

import Mathlib
import Definitions.hex_31.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KernelOfEmbedding
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
import Definitions.hex_33.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RightActionThreeFamilies
import Definitions.hex_ca.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLIota
import Definitions.hex_02.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActMass
import Definitions.hex_be.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ToTermAct
import Theorems.hex_ae.hex_74.Thm_Formalism_L2_SG_Pf_SatGramActL_ChiLeft_kBB_mem
import Theorems.hex_67.hex_fd.Thm_Formalism_L2_SG_Pf_SatGramActL_fundOf_spec
import Theorems.hex_6e.hex_da.Thm_Formalism_L2_SG_Pf_SatGramActR_autFConjN_holds
import Theorems.hex_3d.hex_ce.Thm_Formalism_L2_SG_Pf_SatGramActR_chiNR_holds
import Theorems.hex_5f.hex_fb.Thm_Formalism_L2_SG_Pf_SatGramActR_kOf_mul_right
import Theorems.hex_aa.hex_ae.Thm_Formalism_L2_SG_Pf_SatGramActR_ooR_holds
import Theorems.hex_5a.hex_ce.Thm_Formalism_L2_SG_Pf_SatGramActR_roset_mul_aut
import Theorems.hex_20.hex_77.Thm_Formalism_L2_SG_Pf_SatGramActR_tmap_cls
import Theorems.hex_df.hex_27.Thm_Formalism_L2_SG_Pf_SatGramRep_ampN_of_mk
import Theorems.hex_57.hex_d1.Thm_Formalism_L2_SG_Pf_fundExistsC_holds
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KernelOfEmbedding
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.KernelOfEmbedding
theorem _root_.solution (hB : Formalism.L2.SG.Pf.SatGramActL.ChiNBiAll) (hAR : Formalism.L2.SG.Pf.SatGramRep.AmpRepNC)
    (hOI : OOIntAll X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) (q : {Λ // Λ ∈ Y.what₂ u'})
    (γ : Formalism.L2.SG.Pf.Act.GamL (Y.cs u') q) (t : TT Y u u') (ht : t.lam' = q.1) :
    amp Y (act Y q γ t) = (amp Y t).comp (X.piU u' ((γ.1 : X.B.I.GA).1)⁻¹) := by
  have hβt : Formalism.L2.SG.Pf.Act.isoG γ.1 ∈ Formalism.L2.SG.Saturated.AutF t.lam' (lf D (X.Fu u')) := by
    rw [ht]; exact (isoG_lift Y q γ).2
  have hkt : Formalism.L2.SG.Pf.SatGramActL.kB (Y.cs u') t.lam' γ.1 ∈ X.B.I.Kset := by
    rw [ht]; exact kB_mem q γ
  have hF := Formalism.L2.SG.Pf.fundExistsC_holds D X Y u u'
  have hft := Formalism.L2.SG.Pf.SatGramActL.fundOf_spec hF t
  have hΩ : IsSFund X.B.I (ROset X (X.Fu u) (X.Fu u') t.lam t.lam'
      (Formalism.L2.SG.Pf.SatGramActR.rmul (γ.1 : X.B.I.GA) _ (isoG_lift Y q γ).1 hβt t.rep).1.2) (FundOf t) := by
    have e := Formalism.L2.SG.Pf.SatGramActR.roset_mul_aut (X := X) (F0 := X.Fu u) (Λ := t.lam) hβt t.rep.1.2
    convert hft using 2
    exact e
  show ampN (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') (act Y q γ t) =
    (ampN (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') t).comp (X.piU u' ((γ.1 : X.B.I.GA).1)⁻¹)
  unfold act
  rw [Formalism.L2.SG.Pf.SatGramRep.ampN_of_mk (Y.FN u) (Y.FN u') (hAR D X Y u u') hF hOI (Formalism.L2.SG.Pf.SatGramActR.tmap (γ.1 : X.B.I.GA) (Formalism.L2.SG.Pf.Act.isoG γ.1) Formalism.L2.SG.Pf.SatGramActR.autFConjN_holds (isoG_lift Y q γ).1 t)
    (Formalism.L2.SG.Pf.SatGramActR.rmul (γ.1 : X.B.I.GA) _ (isoG_lift Y q γ).1 hβt t.rep)
    (Formalism.L2.SG.Pf.SatGramActR.tmap_cls _ _ _ _ t hβt) (FundOf t) hΩ]
  rw [Formalism.L2.SG.Pf.SatGramRep.ampN_of_mk (Y.FN u) (Y.FN u') (hAR D X Y u u') hF hOI t t.rep
    (Quot.out_eq t.cls).symm (FundOf t) hft]
  have e2 : ((((Y.cs u').h ((Y.cs u').base t.lam') : X.B.I.Gf) * X.xu u')⁻¹ * ((γ.1 : X.B.I.GA)⁻¹).2 *
      (((Y.cs u').h ((Y.cs u').base t.lam') : X.B.I.Gf) * X.xu u')) =
      (Formalism.L2.SG.Pf.SatGramActL.kB (Y.cs u') t.lam' γ.1)⁻¹ := by
    have eg : (γ.1 : X.B.I.GA).2 = (iotaF X u' γ.1 : X.B.I.Gf) := rfl
    rw [Prod.snd_inv, eg]
    unfold Formalism.L2.SG.Pf.SatGramActL.kB
    group
  have hκ := Formalism.L2.SG.Pf.SatGramActL.ChiLeft.kBB_mem Y u u' t.mem t.mem' t.rep
  have eχ : chiN X (kOf X u u' ((Y.cs u).h ((Y.cs u).base t.lam) : X.B.I.Gf)
      ((Y.cs u').h ((Y.cs u').base t.lam') : X.B.I.Gf) (t.rep.1.1 * (γ.1 : X.B.I.GA)⁻¹)) =
      chiN X (kOf X u u' ((Y.cs u).h ((Y.cs u).base t.lam) : X.B.I.Gf)
        ((Y.cs u').h ((Y.cs u').base t.lam') : X.B.I.Gf) t.rep.1.1) := by
    rw [Formalism.L2.SG.Pf.SatGramActR.kOf_mul_right, e2]
    exact Formalism.L2.SG.Pf.SatGramActR.chiNR_holds hB D X u' ((Y.cs u').h ((Y.cs u').base t.lam')) γ.1 _ hκ hkt
  show ((scl (Y.FN u) (Y.FN u') (X := X) (u := u) (u' := u') * X.volK2 : ℝ) : ℂ) •
      (chiN X (kOf X u u' ((Y.cs u).h ((Y.cs u).base t.lam) : X.B.I.Gf)
        ((Y.cs u').h ((Y.cs u').base t.lam') : X.B.I.Gf) (t.rep.1.1 * (γ.1 : X.B.I.GA)⁻¹)) •
        (haveI := FiniteDimensional.complete ℂ (X.Vpi u)
         OO (Formalism.L2.SG.ProjRows.muInf X.B.I) (FundOf t) (X.Wu u) (X.Wu u')
          (t.rep.1.1.1 * ((γ.1 : X.B.I.GA).1)⁻¹))) = _
  rw [eχ, Formalism.L2.SG.Pf.SatGramActR.ooR_holds D X u u' γ.1 (FundOf t) t.rep.1.1.1]
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp]
end Formalism.L2.SG.Pf.KernelOfEmbedding
