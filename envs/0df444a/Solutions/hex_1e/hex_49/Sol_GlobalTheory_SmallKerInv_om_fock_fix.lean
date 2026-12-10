-- Prove2me | solution 1 for GlobalTheory.SmallKerInv.om_fock_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T09:18:22.270438+00:00
-- url     : https://prove2.me/submissions/9f05391c-b946-4c50-9275-3b7cb8389d25

import Mathlib
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_35.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumFixedByLevelPairAtSelfDualPlaces
import Definitions.hex_df.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeisenbergOperatorFixThetaDatumAwaySplitPlaces
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_55.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelVectorFiniteDatumIsThetaVacuumOff
import Definitions.hex_39.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceIdempotentUnderEqOfLiesOver
import Definitions.hex_75.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyExtUnramTwoNotMem
import Definitions.hex_57.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AeCharUnramAt
import Definitions.hex_61.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryFiniteAdelicGroupSplitFinitePlaceSet
import Definitions.hex_b6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallRouteCombinationMulLiftByDegree
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_a2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLatticeForMatchedFrames
import Theorems.hex_6e.hex_cf.Thm_GlobalTheory_SmallKerInv_idemSum_mul_offP
import Theorems.hex_a2.hex_b2.Thm_GlobalTheory_SmallKerInv_latO_le_true
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bf.hex_fc.Thm_GlobalTheory_FiniteFock_om_pureTensorO_of_finite
import Theorems.hex_21.hex_2f.Thm_GlobalTheory_GalLift_Vec_theta_of_thetaAt
import Theorems.hex_76.hex_e1.Thm_GlobalTheory_GalLift_Vec_theta_pureTensorO
import Theorems.hex_bb.hex_b0.Thm_GlobalTheory_Hk3_heisO_fix_thetaAt_off
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d2.hex_62.Thm_GlobalTheory_VacFixP_vac_fix_on
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.SmallKerInv
open GlobalTheory.FinPl
variable {D : D7}
namespace GlobalTheory.SmallKerInv
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (hW : IsWeilDatumO ψ S T χS χT om) (hθ : IsInfFam θ)
    (LS : Lat S) (LT : Lat T) (P : Pl D → Prop)
    (hP : ∀ v, P v → IsSelfDualC S LS ∧ IsSelfDualC T LT ∧ Tame D v ∧ GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.CharUnramAt D χS v ∧
      GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.CharUnramAt D χT v)
    (e : AE D) (Pset : Finset (Formalism.L2.DIV.Pl D.host.E)) (he : IsIdemSum e Pset)
    (hoff : ∀ PP ∈ Pset, ¬ P (PP.under (𝓞 D.host.F)))
    (f₀ φ f : WO S T → ℂ) (h₀ : IsThetaFunO ψ S T f₀)
    (hlat : IsLatVac (heisO ψ S T) (latO S T (LS : Set _) (LT : Set _) fun _ => True) f₀)
    (hth : IsThetaAt ψ (symplO S T) (heisO ψ S T) e (latO S T (LS : Set _) (LT : Set _) fun _ => True) 1 f₀ φ f)
    (sS BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT BT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ)
    (Q : PolF D T.rank S.rank) (κ : GA D S) (κ' : GA D T) (hκ : InK S LS P κ) (hκ' : InK T LT P κ') :
    om (κ, κ') (pureTensorO ψ θ S T sS sT BS BT f Q) = pureTensorO ψ θ S T sS sT BS BT f Q := by
  have hf : IsThetaFunO ψ S T f := GlobalTheory.GalLift.Vec.theta_of_thetaAt hW.std hθ hth h₀
  have hz : ∀ u ∈ latO S T (LS : Set _) (LT : Set _) P, ∀ a b, e * u a b = 0 ∧ cA D e * u a b = 0 :=
    fun u hu a b => idemSum_mul_offP he hoff hu a b
  have hle := latO_le_true (S := S) (T := T) (LS : Set _) (LT : Set _) P
  have hvac : Vac ψ S T LS LT P f := by
    refine ⟨hf, fun u hu => ?_, fun e' he' u hu hh => ?_⟩
    · exact GlobalTheory.Hk3.heisO_fix_thetaAt_off ψ S T e _ 1 f₀ φ f hth (2 • u)
        (hz _ (AddSubgroup.nsmul_mem _ hu 2)) (hlat.1 u (hle hu))
    · exact GlobalTheory.Hk3.heisO_fix_thetaAt_off ψ S T e _ 1 f₀ φ f hth u (hz u hu) (hlat.2 e' he' u (hle hu) hh)
  have hfix : om (κ, κ') f = f := GlobalTheory.VacFixP.vac_fix_on D ψ S T χS χT om hW LS LT P hP f hvac κ κ' hκ hκ'
  have := GlobalTheory.FiniteFock.om_pureTensorO_of_finite ψ θ S T χS χT om hθ hW sS sT BS BT f
    (fun R => GlobalTheory.GalLift.Vec.theta_pureTensorO hW.std hθ sS BS sT BT hf R)
    κ (GlobalTheory.FinPl.SetCut.grpAt_le_GfC S P hκ.1) κ' (GlobalTheory.FinPl.SetCut.grpAt_le_GfC T P hκ'.1) 1
    (by rw [hfix, one_smul]) Q
  rw [this, one_smul]
end GlobalTheory.SmallKerInv
