-- Prove2me | solution 1 for GlobalTheory.ProjLiftLaw.thF_act_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:59.203221+00:00
-- url     : https://prove2.me/submissions/4b7d6d7f-a5b0-4282-b34a-5a121896240f

import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLevelActionEqInvSmulTranslate
import Definitions.hex_9e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaProjectionIntertwinesLevelLifts
import Definitions.hex_96.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseOfOfPin
import Definitions.hex_7f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorThetaLiftOfBaseLevelLaw
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_89.hex_a4.Thm_Formalism_IndefR_Lev_levChi_ne_zero
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ba.Thm_GlobalTheory_EvalAtUnitVector_eval_injective
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_2b.hex_02.Thm_GlobalTheory_StepLifts_lifts_exist
import Theorems.hex_31.hex_bb.Thm_GlobalTheory_T_weilAction_liftPair_stepVector_invLevelChar
import Theorems.hex_88.hex_4e.Thm_GlobalTheory_ThetaCommutation_exists_adelic_lift
import Theorems.hex_84.hex_1a.Thm_GlobalTheory_ThetaProjEquiv_finiteGroup_acts_by_lift_translation_principalType
import Theorems.hex_35.hex_b2.Thm_GlobalTheory_ThetaProjEquiv_thF_shift_core
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_ThetaProjEquiv_thF_type
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.CommutingRationalGroups GlobalTheory.ThetaProjEquiv GlobalTheory.ThetaCommutation Formalism.IndefR.Lev Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.ProjLiftLaw
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.ProjLiftLaw
theorem _root_.solution (hC : GlobalTheory.Hk3.Core R F) (i : Fin D.R.m) (t : T) (g : G) (κ : (levV R i t).Q) (hκ : IsLiftV R i t g κ)
    (x y : (R.HV i t).H) (hy : (R.HV i t).e y = Bridge.g0Act (levV R i t).ch κ ((R.HV i t).e x)) :
    R.thF i t y = FWT.actW R i (sg0 D A) g (R.thF i t x) := by
  refine (exists_adelic_lift (Vc D i) (R.βV i) (R.datVt i t) κ (R.eG g) hκ (R.cV i).W).elim fun k hk => ?_
  have hk' := hk.1
  refine ((GlobalTheory.StepLifts.lifts_exist R hC.lev i).2 (R.eG g)).elim fun k' hk'' => ?_
  refine (hC.thP.ioP i t).2.2.elim fun v hv0 => hv0.elim fun _ hw => ?_
  have hv := hw.1
  refine ((hC.models.HW i (sg0 D A)).2.1.ge (hC.thP.thF_mem i t x)).elim fun a ha => ?_
  refine ((hC.models.HW i (sg0 D A)).2.1.ge (hC.thP.thF_mem i t y)).elim fun b hb => ?_
  have hg : (R.HW i (sg0 D A)).e (R.gW i (sg0 D A) g a) = FWT.actW R i (sg0 D A) g (R.thF i t x) :=
    (hC.models.gW i (sg0 D A) g a).trans (congrArg (FWT.actW R i (sg0 D A) g) ha)
  have hinj := GlobalTheory.EvalAtUnitVector.eval_injective (R.MW i (sg0 D A)) (R.HW i (sg0 D A)).H (R.HW i (sg0 D A)).e _
    (R.νW i) (R.fdW i) (hC.models.HW i (sg0 D A)).2.2 (fun ρ => v ρ) hv
  have h1 : R.thF i t y (fun ρ => v ρ) = FWT.actW R i (sg0 D A) g (R.thF i t x) (fun ρ => v ρ) := funext fun z =>
    (thF_shift_core R F hC i t (R.eG g) k k' hk' hk''.1 x y (levChi (Vc D i) (R.βV i) (flagL (R.datVt i t)) k)
      (levChi_ne_zero (V := Vc D i) (β := R.βV i) (flagL (R.datVt i t)) k)
      (GlobalTheory.T.weilAction_liftPair_stepVector_invLevelChar R hC.lev hC.models.inf hC.thP.ωP hC.thP.vP i t (R.eG g) k k' hk' hk'')
      (fun h => (congrFun hy h).trans (hk.2 _ h)) v z).trans
    (finiteGroup_acts_by_lift_translation_principalType R i (R.eG g) k' hk'' _ (thF_type R hC.thP.thF_mem i t x _) z).symm
  have h2 : b = R.gW i (sg0 D A) g a := hinj
    ((congrArg (fun U : MMap (R.MW i (sg0 D A)) => U fun ρ => v ρ) hb).trans
      (h1.trans (congrArg (fun U : MMap (R.MW i (sg0 D A)) => U fun ρ => v ρ) hg).symm))
  exact hb.symm.trans ((congrArg (R.HW i (sg0 D A)).e h2).trans hg)
end GlobalTheory.ProjLiftLaw
