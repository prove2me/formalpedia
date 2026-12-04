-- Prove2me | solution 1 for Formalism.L2.SG.Pf.automorphic_bundle_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:24:05.028883+00:00
-- url     : https://prove2.me/submissions/0499ed01-64dd-4a9b-b508-b18408555f5e

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Theorems.hex_c4.hex_e9.Thm_Formalism_L2_SG_Pf_BunT_ctens_inner
import Theorems.hex_a5.hex_b0.Thm_Formalism_L2_SG_Pf_BunT_cop_ctens
import Theorems.hex_d5.hex_18.Thm_Formalism_L2_SG_Pf_BunT_ctens_dense
import Theorems.hex_29.hex_8e.Thm_Formalism_L2_SG_Pf_BunM_regR_spec
import Theorems.hex_35.hex_ae.Thm_Formalism_L2_SG_Pf_BunM_regR_iso
import Theorems.hex_c1.hex_b9.Thm_Formalism_L2_SG_Pf_BunM_regR_meas
import Theorems.hex_41.hex_8d.Thm_Formalism_L2_SG_Pf_BunM_exists_opInt
import Theorems.hex_85.hex_0e.Thm_Formalism_L2_SG_Pf_BunD_hc_cast
import Theorems.hex_f8.hex_9c.Thm_Formalism_L2_SG_Pf_BunD_lambda_highest_weight_eq
import Theorems.hex_06.hex_8b.Thm_Formalism_L2_SG_Pf_BunD_epsilon_signature_eq
import Theorems.hex_b5.hex_0a.Thm_Formalism_L2_SG_Pf_BunD_gapBig_of
import Theorems.hex_9c.hex_3a.Thm_Formalism_L2_SG_Pf_BunD_coef_int_gen
import Theorems.hex_ee.hex_f2.Thm_Formalism_L2_SG_Pf_BunEx_eAdm
import Theorems.hex_67.hex_eb.Thm_Formalism_L2_SG_Pf_BunEx_eInt
import Theorems.hex_ef.hex_c8.Thm_Formalism_L2_SG_Pf_BunEx_ds_exists
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_97.hex_85.Thm_Formalism_MainNotions_S_Inh_aut_isHCParam_lamS
import Theorems.hex_ad.hex_ec.Thm_Formalism_MainNotions_epsilon_signature_eq
import Theorems.hex_09.hex_8b.Thm_Formalism_MainNotions_lambda_highest_weight_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.BunEx
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hDS : Formalism.MainNotions.DiscreteSeriesWeylDimension.DiscreteSeriesExistsG) (D : D7) : BunExists D := by
  intro hC hG A L P Rf
  choose Hv nv iv σv hσv using ds_exists hDS hG A
  letI : ∀ v, NormedAddCommGroup (Hv v) := nv
  letI : ∀ v, InnerProductSpace ℂ (Hv v) := iv
  haveI hCv : ∀ v, CompleteSpace (Hv v) := fun v => (hσv v).1
  have hw : ∀ v, ∃ w : Hv v, IsLowUnit (A.I.ε v) (lamOf A v) (σv v) w := by
    intro v
    obtain ⟨S, hS⟩ := (hσv v).2.2.2.2.2.1
    obtain ⟨u, huS, hu0, -⟩ := hS.2.2.2.1
    refine ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
    · have hmem : u ∈ lowKSub (A.I.ε v) (lamOf A v) (σv v) :=
        (le_sSup (s := {S | IsKTypeOf (A.I.ε v) (σv v) (Formalism.QuantumDeterminants.lowK (A.I.ε v) (lamOf A v)) S}) hS) huS
      exact Submodule.smul_mem _ _ hmem
  choose wv hwv using hw
  have hN : 2 * D.R.rS + D.R.k + 1 = A.I.n := (Formalism.MainNotions.S.dimS_eq D.R).trans A.n_eq.symm
  have hci : ∀ v, Integrable (fun g : Formalism.REAL.UJ (A.I.ε v) => ⟪wv v, σv v (uMat g) (wv v)⟫_ℂ)
      (Formalism.REAL.muG (A.I.ε v)) := by
    intro v
    have hp48 : Formalism.QuantumDeterminants.IsHCParam (Formalism.MainNotions.CayleySignature.lam48 D.R.k D.R.rS (BunD.v48 D (A.pl v)) (BunD.b48 D (A.pl v))) := by
      have e : Formalism.MainNotions.CayleySignature.lam48 D.R.k D.R.rS (BunD.v48 D (A.pl v)) (BunD.b48 D (A.pl v)) =
          fun i => lamS D.R (D.hc (A.pl v)) (Fin.cast (Formalism.MainNotions.S.dimS_eq D.R) i) := funext (BunD.lambda_highest_weight_eq D (A.pl v))
      rw [e]
      exact BunD.hc_cast _ (Formalism.MainNotions.S.Inh.aut_isHCParam_lamS D.R (D.hc (A.pl v)))
    refine BunD.coef_int_gen hC D.R.k D.R.rS (BunD.v48 D (A.pl v)) (BunD.b48 D (A.pl v)) hp48
      (BunD.gapBig_of D hG (A.pl v)) A.I.n hN (A.I.ε v) (lamOf A v) (fun i => ?_) (fun i => ?_) (Hv v) (σv v)
      (hσv v) (wv v) (hwv v)
    · rw [A.eps_eq, BunD.epsilon_signature_eq]; rfl
    · rw [BunD.lambda_highest_weight_eq]; rfl
  have hph : Integrable (Formalism.L2.SG.ProjRows.phInf A.I σv wv fun v => fdegOf (Formalism.REAL.muG (A.I.ε v)) (σv v) (wv v))
      (Formalism.L2.SG.ProjRows.muInf A.I) := by
    unfold Formalism.L2.SG.ProjRows.phInf Formalism.L2.SG.ProjRows.mInf
    have hP := Integrable.fintype_prod_dep (E := fun v => Formalism.REAL.UJ (A.I.ε v))
      (f := fun v (g : Formalism.REAL.UJ (A.I.ε v)) => ⟪wv v, σv v (uMat g) (wv v)⟫_ℂ)
      (μ := fun v => Formalism.REAL.muG (A.I.ε v)) hci
    have hS : Integrable (fun x : A.I.Ginf => star (∏ v, ⟪wv v, σv v (uMat (x v)) (wv v)⟫_ℂ))
        (Formalism.L2.SG.ProjRows.muInf A.I) :=
      (hP.norm).mono' (continuous_star.comp_aestronglyMeasurable hP.1)
        (Filter.Eventually.of_forall fun x => by rw [norm_star])
    exact hS.const_mul _
  let l : List (InfinitePlace A.I.F) := (Finset.univ : Finset (InfinitePlace A.I.F)).toList
  have hten : A.I.IsHilbTensor σv (Hs := BunT.Cw Hv l) (fun g => BunT.cop Hv l (fun v => σv v (uMat (g v))))
      (BunT.ctens Hv l) := by
    refine ⟨fun x y => ?_, fun g x => BunT.cop_ctens Hv l _ x, BunT.ctens_dense Hv l (Finset.nodup_toList _)⟩
    rw [BunT.ctens_inner, Finset.prod_map_toList]
  have heint := eInt A P Rf (BunM.muF A.I)
  obtain ⟨Re, hRe⟩ := BunM.exists_opInt (BunM.muF A.I) (fun g => BunM.regR A.I (1, g))
    (fun g x => BunM.regR_iso A.I _ x)
    (fun x y => (BunM.regR_meas A.I x y).comp_measurable measurable_prodMk_left) _ heint
  obtain ⟨Rph, hRph⟩ := BunM.exists_opInt (Formalism.L2.SG.ProjRows.muInf A.I) (fun y => BunM.regR A.I (y, 1))
    (fun g x => BunM.regR_iso A.I _ x)
    (fun x y => (BunM.regR_meas A.I x y).comp_measurable measurable_prodMk_right) _ hph
  exact ⟨{ μf := BunM.muF A.I
           fund := BunM.fundF A.I
           fund_spec := BunM.fundF_isFund A.I _
           H := Hv
           hN := nv
           hI := iv
           hC := hCv
           σ := σv
           w := wv
           Hs := BunT.Cw Hv l
           σs := fun g => BunT.cop Hv l (fun v => σv v (uMat (g v)))
           tens := BunT.ctens Hv l
           tens_spec := hten
           R := BunM.regR A.I
           R_spec := BunM.regR_spec A.I
           e_adm := eAdm A P Rf _
           Re := Re
           Re_spec := ⟨heint, hRe⟩
           ds := hσv
           low := hwv
           Rph := Rph
           Rph_spec := hRph
           ph_int := hph }⟩
end Formalism.L2.SG.Pf
