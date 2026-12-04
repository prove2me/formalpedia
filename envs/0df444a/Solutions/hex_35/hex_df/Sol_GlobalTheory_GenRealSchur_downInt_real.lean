-- Prove2me | solution 1 for GlobalTheory.GenRealSchur.downInt_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:39:19.262458+00:00
-- url     : https://prove2.me/submissions/86c8b429-de95-45b5-80ad-a9ef296869a9

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRangeSrcForm
import Definitions.hex_28.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableOnDownwardThetaLiftIntegrandStatement
import Definitions.hex_51.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralFundamentalDomainRightTranslateInvari
import Definitions.hex_12.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealFockAction
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftVanishesSingleCoefficientOfKernelKills
import Theorems.hex_ea.hex_1a.Thm_P2M_GlobalTheory_GenRealSchur_extV_left__f7f44dfa3ec2
import Theorems.hex_5e.hex_d9.Thm_GlobalTheory_GenRealSchur_extV_real
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_8c.hex_57.Thm_GlobalTheory_ChainOnto_setIntegral_fd_mul_right
import Theorems.hex_7e.hex_77.Thm_GlobalTheory_Proof_RealFockActionTwistedOperators_thetaKO_mul_right
import Theorems.hex_ff.hex_ee.Thm_GlobalTheory_Proof_RealFockActionTwistedOperators_thetaKO_rat_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory GlobalTheory.GenRealSchur
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) (y : (R.HV i t).H) (g : GA D (Wc D i))
variable {R i t y g}
namespace GlobalTheory.GenRealSchur
theorem _root_.solution (hM : R.IsModels) (hP : R.IsThP) (x : LowT (R.MW i (sg0 D A))) (w : (R.cV i).W)
    (l : (R.cV i).W →ₗ[ℂ] ℂ) {u : GA D (Vc D i)} (hu : u ∈ GinfC (Vc D i)) :
    downInt R i t y (phi R i t x ((R.cV i).ρ u w)) l g = downInt R i t y (phi R i t x w) (l ∘ₗ (R.cV i).ρ u) g := by
  have hD := hM.νV i t
  have hHaar : (R.νV i t).IsHaarMeasure := hD.1.1
  have hΦ : ∀ γ ∈ GQ (Vc D i), ∀ h, thetaKO (R.ωP i t) (γ * h) g (phi R i t x w) * (l ∘ₗ (R.cV i).ρ u) (R.extV i t y (γ * h)) =
      thetaKO (R.ωP i t) h g (phi R i t x w) * (l ∘ₗ (R.cV i).ρ u) (R.extV i t y h) := by
    intro γ hγ h
    have a1 := GlobalTheory.Proof.RealFockActionTwistedOperators.thetaKO_rat_mul (hP.ωP i t) (hP.pt_theta i t (R.ioP i x w)) hγ h g
    have a2 := extV_left' (y := y) hM hγ h
    exact congrArg₂ (· * ·) a1 (congrArg _ a2)
  have e : ∀ h, thetaKO (R.ωP i t) h g (phi R i t x ((R.cV i).ρ u w)) * l (R.extV i t y h) =
      thetaKO (R.ωP i t) (h * u) g (phi R i t x w) * (l ∘ₗ (R.cV i).ρ u) (R.extV i t y (h * u)) := by
    intro h
    have e1 : phi R i t x ((R.cV i).ρ u w) = R.ωP i t (u, 1) (phi R i t x w) := ((hP.ioP i t).1 u hu x w).symm
    have e3 := (GlobalTheory.Proof.RealFockActionTwistedOperators.thetaKO_mul_right (R.ωP i t) (phi R i t x w) h u g).symm
    have e2 := extV_real (y := y) hu h
    exact congrArg₂ (· * ·) ((congrArg _ e1).trans e3) (congrArg l e2.symm)
  have key := GlobalTheory.ChainOnto.setIntegral_fd_mul_right D (Vc D i) (R.νV i t) (R.fdV i t) hHaar hD.2
    (fun h => thetaKO (R.ωP i t) h g (phi R i t x w) * (l ∘ₗ (R.cV i).ρ u) (R.extV i t y h)) hΦ u
  exact (integral_congr_ae (Filter.Eventually.of_forall e)).trans key
end GlobalTheory.GenRealSchur
