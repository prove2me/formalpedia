-- Prove2me | solution 1 for UpperTheory.MayerVietorisKummerChernClass.exists_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T23:12:24.301596+00:00
-- url     : https://prove2.me/submissions/33b07549-81fe-47c5-8907-ed8042918bc6

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Definitions.hex_64.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSequenceEtaleTateTwistStatement
import Definitions.hex_41.hex_e7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KummerCocycleMayerVietorisOfCover
import Theorems.hex_38.hex_39.Thm_UpperTheory_MayerVietorisKummerChernClass_ev_res
import Theorems.hex_74.hex_51.Thm_UpperTheory_MayerVietorisKummerChernClass_ev_ext
import Theorems.hex_a4.hex_2c.Thm_UpperTheory_MayerVietorisKummerChernClass_unitsSimplexOne_restrict
import Theorems.hex_a9.hex_11.Thm_UpperTheory_MayerVietorisKummerChernClass_unitsSimplexTwo_restrict
import Theorems.hex_61.hex_3f.Thm_UpperTheory_MayerVietorisKummerChernClass_F1
import Theorems.hex_15.hex_b0.Thm_UpperTheory_MayerVietorisKummerChernClass_F2
import Theorems.hex_09.hex_a1.Thm_UpperTheory_MayerVietorisKummerChernClass_F3
import Theorems.hex_83.hex_ec.Thm_UpperTheory_MayerVietorisKummerChernClass_ev_neg
import Theorems.hex_2c.hex_be.Thm_UpperTheory_MayerVietorisKummerChernClass_sec_map_neg
import Theorems.hex_7f.hex_14.Thm_UpperTheory_MayerVietorisKummerChernClass_sec_map_zero
import Theorems.hex_b5.hex_a2.Thm_UpperTheory_MayerVietorisKummerChernClass_neg2
import Theorems.hex_ac.hex_f2.Thm_UpperTheory_MayerVietorisKummerChernClass_oneSimplex_eq_mkOfVertices
import Theorems.hex_0a.hex_e0.Thm_UpperTheory_MayerVietorisKummerChernClass_twoSimplex_eq_mkOfVertices
import Theorems.hex_07.hex_d1.Thm_GlobalTheory_EtC_CupSpec_ev_ext
import Theorems.hex_7a.hex_d8.Thm_GlobalTheory_EtC_CupSpec_ev_res
import Theorems.hex_42.hex_f8.Thm_GlobalTheory_T_chosenInjectiveResolutionEtaleSheaf_sections_exactness
import Theorems.hex_5b.hex_33.Thm_GlobalTheory_T_etaleCochainEvalOnSimplex_differential_values
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_10.hex_95.Thm_P2M_GlobalTheory_T_exists_cochain_ev_eq_of_natural__79c43b75bf58
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.MayerVietorisKummerChernClass
variable {q : ℕ} [NeZero q]
namespace UpperTheory.MayerVietorisKummerChernClass
theorem _root_.solution (Z : Cocycle ((chains (ZMod q)).obj (EG q)) (res _ (tw q 1)) 2)
    (hZ : IsC q (fun _ x => lineUnit (pr q) x) Z.1) :
    ∃ Θ : Cochain ((chains (ZMod q)).obj (EG q)) (res _ (tw q 1)) 1,
      (∀ (U : Scheme.{0}) (x : Sx (EG q) 0 U), ev Θ 0 1 (by simp) U x = G1 x.2 Z (x.1 0) 1) ∧
      (∀ (U : Scheme.{0}) (x : Sx (EG q) 1 U), ev Θ 1 0 (by simp) U x = -G2 x.2 Z (x.1 0) (x.1 1) 1) ∧
      δ 1 2 Θ = -Z.1 := by
  obtain ⟨Θ, hΘ⟩ := GlobalTheory.T.exists_cochain_ev_eq_of_natural' (ZMod q) (E := EG q) (I := res _ (tw q 1)) (n := 1) (thetaFam Z) (by
    intro p s h V U g x
    rcases p with _ | _ | p
    · obtain rfl : s = 1 := by omega
      change Sec.res g (ev Z.1 1 1 _ U _) = ev Z.1 1 1 _ V _
      rw [ev_res, unitsSimplexOne_restrict, map_one]
      rfl
    · obtain rfl : s = 0 := by omega
      change Sec.res g (-ev Z.1 2 0 _ U _) = -ev Z.1 2 0 _ V _
      refine (map_neg _ _).trans (congrArg Neg.neg ?_)
      refine (ev_res _ _ _ _ g _).trans ?_
      rw [unitsSimplexTwo_restrict, map_one]
      rfl
    · exact map_zero _)
  have h0 : ∀ (U : Scheme.{0}) (x : Sx (EG q) 0 U), ev Θ 0 1 (by simp) U x = G1 x.2 Z (x.1 0) 1 :=
    fun U x => hΘ 0 1 _ U x
  have h1 : ∀ (U : Scheme.{0}) (x : Sx (EG q) 1 U), ev Θ 1 0 (by simp) U x = -G2 x.2 Z (x.1 0) (x.1 1) 1 :=
    fun U x => hΘ 1 0 _ U x
  refine ⟨Θ, h0, h1, ev_ext _ _ fun p s hs U x => ?_⟩
  rw [ev_neg]
  rcases p with _ | _ | _ | p
  · obtain rfl : s = 2 := by omega
    have h := ((GlobalTheory.T.etaleCochainEvalOnSimplex_differential_values (ZMod q) (n := 1) (m := 2) (by norm_num) Θ U).1 x)
    rw [h, h0, F1 _ Z hZ, hZ.1, neg_zero]
  · obtain rfl : s = 1 := by omega
    have h := (GlobalTheory.T.etaleCochainEvalOnSimplex_differential_values (ZMod q) (n := 1) (m := 2) (by norm_num) Θ U).2 0 0 1 (by simp) (by simp) x
    rw [h, h1, Fin.sum_univ_two]
    have e0 : ev Θ 0 1 _ U (x.face 0) = G1 x.2 Z (x.1 1) 1 := h0 U _
    have e1 : ev Θ 0 1 _ U (x.face 1) = G1 x.2 Z (x.1 0) 1 := h0 U _
    rw [e0, e1]
    have h2 := F2 x.2 Z hZ (x.1 0) (x.1 1) 1
    have e3 : ev Z.1 (0 + 1) 1 hs U x = G1 x.2 Z (x.1 0) (x.1 1) := congrArg _ (oneSimplex_eq_mkOfVertices x)
    rw [e3, sec_map_neg, h2, neg2]
    simp
    abel
  · obtain rfl : s = 0 := by omega
    have h := (GlobalTheory.T.etaleCochainEvalOnSimplex_differential_values (ZMod q) (n := 1) (m := 2) (by norm_num) Θ U).2 1 (-1) 0 (by simp) (by simp) x
    have hs' : Subsingleton (Sec ((res _ (tw q 1)).X (-1)) U) := (GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness _ (tw q 1) U).2.2.2 (-1) (by omega)
    have f0 : ev Θ 1 0 _ U (x.face 0) = -G2 x.2 Z (x.1 1) (x.1 2) 1 := h1 U _
    have f1 : ev Θ 1 0 _ U (x.face 1) = -G2 x.2 Z (x.1 0) (x.1 2) 1 := h1 U _
    have f2 : ev Θ 1 0 _ U (x.face 2) = -G2 x.2 Z (x.1 0) (x.1 1) 1 := h1 U _
    rw [h, Fin.sum_univ_three, Subsingleton.elim (ev Θ (1 + 1) (-1) _ U x) 0, f0, f1, f2, sec_map_zero, neg2]
    have h3 := F3 x.2 Z hZ (x.1 0) (x.1 1) (x.1 2) 1
    have e3 : ev Z.1 (1 + 1) 0 hs U x = G2 x.2 Z (x.1 0) (x.1 1) (x.1 2) := congrArg _ (twoSimplex_eq_mkOfVertices x)
    rw [e3, ← sub_eq_zero.1 h3]
    simp
    abel
  · have : Subsingleton (Sec ((res _ (tw q 1)).X s) U) := (GlobalTheory.T.chosenInjectiveResolutionEtaleSheaf_sections_exactness _ (tw q 1) U).2.2.2 s (by omega)
    exact Subsingleton.elim _ _
end UpperTheory.MayerVietorisKummerChernClass
