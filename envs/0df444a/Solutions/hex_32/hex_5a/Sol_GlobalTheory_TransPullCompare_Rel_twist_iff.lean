-- Prove2me | solution 1 for GlobalTheory.TransPullCompare.Rel.twist_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:16:56.464279+00:00
-- url     : https://prove2.me/submissions/240044e5-07a5-404c-a9f2-a6f47e914436

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_a7.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EndomorphismPullbackRigid
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_f7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTranslatedPullOfIsTransPull
import Theorems.hex_4b.hex_65.Thm_GlobalTheory_TransPullCompare_exists_loc
import Theorems.hex_1d.hex_22.Thm_GlobalTheory_TransPullCompare_Rel_germ_isoVal
import Theorems.hex_2d.hex_b6.Thm_GlobalTheory_TransPullCompare_Rel_stalk_val
import Theorems.hex_fa.hex_4f.Thm_GlobalTheory_TransPullCompare_germ_secVal
import Theorems.hex_16.hex_0d.Thm_GlobalTheory_TransPullCompare_stalk_sval
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_TransPullCompare_id_left_eq
import Theorems.hex_50.hex_61.Thm_GlobalTheory_TransPullCompare_some_good
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_f5.hex_d6.Thm_GlobalTheory_VVRank_isTwistPull_of_sv
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d1.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_twist_val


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (endT IsNormEnd)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PtTie GlobalTheory.IndefiniteRowSideFullHecke.EndomorphismPullbackRigid
open GlobalTheory GlobalTheory.TransPullCompare
variable {X : Scheme.{0}} {A : Over X}
variable {L : LB A.left} {T : Over X} {m f : T ⊗ A ⟶ A} {a b : ℤ}
  {α : TwoGen L m a b} {w : LB.Iso (PullPow L f b) (PowOver L a T)}
namespace GlobalTheory.TransPullCompare
namespace Rel
theorem _root_.solution [GrpObj A] (hL : L.IsLB) (h : Rel α w) (hα : α.IsGen) (s : LB.Sec (LPow A L b T))
    (s' : LB.Sec (LPow A L a T)) :
    IsTwistPull A L (lift (fst T A) m) m (lift_snd _ _) a b α s s' ↔ Carries w s s' := by
  obtain rfl := h.1
  have e : ∀ {W : Over X} (t : W ⟶ T) (v : W ⟶ A),
      (lift t v).left ≫ (lift (fst T A) m).left = (lift t (lift t v ≫ m)).left := fun t v => by
    rw [← Over.comp_left, comp_lift, lift_fst]
  constructor
  · intro H W t v i j hi hj
    refine fn_ext fun z _ => ?_
    obtain ⟨J, hJ⟩ := some_good hL z
    have k := twist_val H (lift t v).left z hJ
    rw [e] at k
    refine (germ_secVal s' t v i hi z hJ).trans (Eq.trans ?_ ((gs_mul _ z ⊤ trivial _ _).trans (congrArg₂ (· * ·)
      ((gs_unit _ z ⊤ trivial _).trans (congrArg Units.val (h.germ_isoVal hα t v _ rfl i j hi hj z hJ)))
      (germ_secVal s t _ j hj z hJ))).symm)
    refine (congrArg _ k).trans ?_
    rw [← _root_.mul_assoc, ← _root_.mul_assoc, ← Units.val_mul, ← Units.val_mul, zpow_neg, mul_right_comm _ _ (tr L _ z j J ^ b),
      inv_mul_cancel_right]
  · intro H
    refine VVRank.isTwistPull_of_sv A hL hα fun y J hJ => ?_
    obtain ⟨W, p, z, rfl, inj, hl⟩ := exists_loc (W := T ⊗ A) y hJ ![snd T A, lift (fst T A) (snd T A) ≫ m]
    have e' : lift (p ≫ fst T A) (p ≫ snd T A) ≫ m = p ≫ lift (fst T A) (snd T A) ≫ m := by
      rw [← comp_lift, Category.assoc]
    have hj : Lands L (lift (p ≫ fst T A) (p ≫ snd T A) ≫ m) (J (lift (fst T A) (snd T A) ≫ m).left) := e' ▸ hl 1
    have k := congrArg (gs (𝟙 _) z ⊤) (H W (p ≫ fst T A) (p ≫ snd T A) _ _ (hl 0) hj)
    rw [id_left_eq, e]
    apply inj
    refine (stalk_sval s' p z _ _ rfl rfl (hl 0)).trans (k.trans ((gs_mul _ z ⊤ trivial _ _).trans
      (Eq.trans ?_ (map_mul _ _ _).symm)))
    exact congrArg₂ (· * ·) ((gs_unit _ z ⊤ trivial _).trans
      (congrArg Units.val (h.stalk_val p z hJ _ _ _ rfl rfl rfl rfl (hl 0) hj)).symm)
      (stalk_sval s p z _ _ rfl e'.symm hj).symm
end Rel
end GlobalTheory.TransPullCompare
