-- Prove2me | solution 1 for PositivityTheory.ThKRed.HK.params_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:00:07.953263+00:00
-- url     : https://prove2.me/submissions/a3284219-7dfa-433b-8c08-61228b114d98

import Mathlib
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_6b.hex_78.Def_Development_WeilBound_ThetaLifts_Reductions_WeightConstants_Bridge
import Theorems.hex_36.hex_53.Thm_PositivityTheory_ThKRed_HK_dense_atInf
import Theorems.hex_6c.hex_4e.Thm_PositivityTheory_ThKRed_HK_ext_alg
import Theorems.hex_10.hex_4c.Thm_PositivityTheory_ThKRed_HK_norm_ext
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_2e.hex_8d.Thm_GroundTheory_Global_HeckeCharacter_infiniteParams_unique
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_85.hex_b5.Thm_GroundTheory_Global_divisorSum_bot
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
import Theorems.hex_13.hex_f0.Thm_GroundTheory_Global_idealDivisors_bot
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_26.hex_97.Thm_P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.divisorSum_bot
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.gaussianSchwartz_apply
attribute [local simp] GroundTheory.Global.idealDivisors_bot
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKRed PositivityTheory.ThKRed.HK
open NumberField IsDedekindDomain Complex Topology
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open Formalism.L2.Host (HChar atInf atFin unif unif_spec)
open GlobalTheory.CMVal (IsHeckeL IsCMType eulerFactor)
variable {E : Type} [Field E] [NumberField E]
namespace PositivityTheory.ThKRed.HK
theorem _root_.solution (χ : HChar E) (hu : χ.IsUnitary) [IsTotallyComplex E] (m : InfinitePlace E → ℤ)
    (h : ∀ k : Eˣ, ((χ.inf k : ℂˣ) : ℂ) = ∏ w : InfinitePlace E, (w.embedding k / ((‖w.embedding k‖ : ℝ) : ℂ)) ^ m w)
    (w : InfinitePlace E) : (hc χ hu).infiniteParams w = (m w, 0) := by
  classical
  let A : (∀ w : InfinitePlace E, (w.Completion)ˣ) → ℂ := fun x => ∏ w, ((hc χ hu).infiniteComponent w (x w) : ℂ)
  let B : (∀ w : InfinitePlace E, (w.Completion)ˣ) → ℂ := fun x =>
    ∏ w, (extensionEmbedding w (x w : w.Completion) / ((‖(x w : w.Completion)‖ : ℝ) : ℂ)) ^ m w
  have hA : Continuous A := continuous_finsetProd _ fun w _ =>
    continuous_subtype_val.comp (((hc χ hu).infiniteComponent w).continuous.comp (continuous_apply w))
  have hn : ∀ (w : InfinitePlace E) (a : (w.Completion)ˣ), ((‖(a : w.Completion)‖ : ℝ) : ℂ) ≠ 0 := fun w a =>
    ofReal_ne_zero.2 (norm_ne_zero_iff.2 a.ne_zero)
  have hB : Continuous B := continuous_finsetProd _ fun w _ => by
    have hv : Continuous fun x : (∀ w : InfinitePlace E, (w.Completion)ˣ) => (x w : w.Completion) :=
      Units.continuous_val.comp (continuous_apply w)
    refine Continuous.zpow₀ (((isometry_extensionEmbedding w).continuous.comp hv).div
      (continuous_ofReal.comp hv.norm) fun x => hn w _) _ fun x => Or.inl ?_
    exact div_ne_zero ((map_ne_zero _).2 (x w).ne_zero) (hn w _)
  have hAB : A = B := dense_atInf.equalizer hA hB (funext fun k => by
    change A _ = B _
    have e1 : ((χ.inf k : ℂˣ) : ℂ) = A fun w => atInf w k := by
      simp only [A, Formalism.L2.Host.HChar.inf, Formalism.L2.Host.infDiag, MonoidHom.comp_apply, MonoidHom.finsetProd_apply, map_prod,
        Units.coe_prod]
      rfl
    rw [← e1, h]
    refine Finset.prod_congr rfl fun w _ => ?_
    have e2 : ((atInf w k : (w.Completion)ˣ) : w.Completion) = algebraMap E w.Completion k := rfl
    rw [e2, ← norm_ext, ext_alg])
  refine ((hc χ hu).infiniteParams_unique w (p := (m w, 0))
    (fun hw => absurd hw (not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w))) fun a => ?_).symm
  have h1 := congrFun hAB (Pi.mulSingle w a)
  simp only [A, B] at h1
  rw [Finset.prod_eq_single w (fun u _ hu' => by rw [Pi.mulSingle_eq_of_ne hu', map_one]; rfl) (by simp),
    Finset.prod_eq_single w (fun u _ hu' => by rw [Pi.mulSingle_eq_of_ne hu']; simp) (by simp),
    Pi.mulSingle_eq_same] at h1
  rw [h1]
  simp
end PositivityTheory.ThKRed.HK
