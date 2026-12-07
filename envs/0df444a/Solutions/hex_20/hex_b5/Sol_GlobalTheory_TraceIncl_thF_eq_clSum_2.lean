-- Prove2me | solution 2 for GlobalTheory.TraceIncl.thF_eq_clSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:45:27.939009+00:00
-- url     : https://prove2.me/submissions/d503ace5-67a7-46db-8bef-a19f066384a8

import Mathlib
import Definitions.hex_27.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodLiftOnto
import Definitions.hex_83.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InjAndRatOfLi
import Definitions.hex_a6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpMSelfEqZero
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_07.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralEqSumOfSurjective
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueCharIsOfFinOrder
import Definitions.hex_9b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlDetEqOneOfMemUnip
import Definitions.hex_c8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodFormsCoordinateMapMemOfLiftsMem
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaKernelFiniteAdelicLawsStatement
import Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRangeSrcForm
import Theorems.hex_53.hex_d7.Thm_GlobalTheory_TraceIncl_kernelLaws
import Theorems.hex_97.hex_3a.Thm_GlobalTheory_TraceIncl_clSum_eval
import Theorems.hex_a7.hex_3a.Thm_GlobalTheory_TraceIncl_integrand_eq
import Theorems.hex_d1.hex_10.Thm_GlobalTheory_TraceIncl_thF_eq_integral
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_19.hex_c5.Thm_GlobalTheory_ClassUnfold_integral_eq_classSum
import Theorems.hex_f4.hex_51.Thm_GlobalTheory_PresBasic_extMem
import Theorems.hex_77.hex_d1.Thm_GlobalTheory_TraceIncl_KernelLaws_form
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.OnTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling GlobalTheory.PresBasic
open GlobalTheory GlobalTheory.TraceIncl
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m) (t : T0)
variable {R i t}
namespace GlobalTheory.TraceIncl
theorem _root_.solution (hM : R.IsModels) (hP : R.IsThP) (hT : DatumType R i t) (f : (A.MtCSD i t).Forms)
    (v : ∀ ρ, lowT (R.MW i (sg0 D A)) ρ) :
    R.thF i t (jVx R i t f) (fun ρ => v ρ) = clSum (presV R i t) (kern R i t) f v := by
  have hF : (R.HV i t).e (jVx R i t f) = (presV R i t).ext f := hM.jV i t f
  funext g
  have key := GlobalTheory.ClassUnfold.integral_eq_classSum (Vc D i) (R.βV i) (R.datVt i t) (R.νV i t) (R.fdV i t) rfl (hM.νV i t) _ (presV R i t).y
    (presV R i t).reps (fun c => Finite.of_equiv _ ((presV R i t).stabI c).toEquiv)
    (fun h => kern R i t h ((presV R i t).ext f h) v g)
    (fun γ h k => congrFun (congrFun ((kernelLaws hM hP hT).form (extMem (presV R i t) f) γ h k) v) g)
  refine Eq.trans ?_ (key.trans (clSum_eval f v g).symm)
  refine (thF_eq_integral hP _ v g).trans ?_
  have e : (fun h => Datum.thetaKO (R.ωP i t) h g (R.ptP i t (R.ioP i (PiTensorProduct.tprod ℂ v)
      (R.extV i t (jVx R i t f) h)))) = fun h => kern R i t (fin _ h) ((presV R i t).ext f (fin _ h)) v g :=
    funext fun h => (integrand_eq hM hP hT (jVx R i t f) v g h).trans (by rw [hF])
  exact congrArg (fun F : GA D (Vc D i) → ℂ => ∫ h in R.fdV i t, F h ∂(R.νV i t)) e
end GlobalTheory.TraceIncl
