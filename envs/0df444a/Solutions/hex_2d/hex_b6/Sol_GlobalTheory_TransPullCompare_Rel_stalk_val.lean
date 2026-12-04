-- Prove2me | solution 1 for GlobalTheory.TransPullCompare.Rel.stalk_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:50:30.677267+00:00
-- url     : https://prove2.me/submissions/010b2007-d8dd-490d-ac38-cbb99f8ae017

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
import Theorems.hex_d2.hex_6e.Thm_GlobalTheory_TransPullCompare_mem_div_iff
import Theorems.hex_d7.hex_eb.Thm_GlobalTheory_TransPullCompare_gm_appLE
import Theorems.hex_7a.hex_2c.Thm_GlobalTheory_TransPullCompare_gm_stalk
import Theorems.hex_e1.hex_6d.Thm_GlobalTheory_TransPullCompare_lift_left_snd
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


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
variable {α : TwoGen L m a b} {w : LB.Iso (PullPow L f b) (PowOver L a T)}
namespace GlobalTheory.TransPullCompare
namespace Rel
theorem _root_.solution (h : Rel α w) {W W' : Over X} (p : W' ⟶ W) (z : W'.left) {J} (hJ : Good L (p.left z) J)
    (t : W ⟶ T) (v u : W ⟶ A) (hu : lift t v ≫ f = u) {t' : W' ⟶ T} {v' u' : W' ⟶ A} (ht : p ≫ t = t') (hv : p ≫ v = v')
    (hu' : lift t' v' ≫ f = u') (hi : Lands L v' (J v.left)) (hj : Lands L u' (J u.left)) :
    stU p.left z (val α (lift t v).left (p.left z) J) = gm (𝟙 _) z ⊤ (isoVal w t' v' u' hu' _ _ hi hj) := by
  obtain ⟨rfl, H⟩ := h
  subst ht hv hu
  have hm : (lift (p ≫ t) (p ≫ v)).left z ∈ LB.wchart L ![(snd T A).left, m.left] ![J v.left, J (lift t v ≫ m).left] :=
    (mem_div_iff (a := a) (b := b) _ _).1
      ⟨Lands.le_wchart (lift_snd _ _) hi trivial, Lands.le_wchart hu' hj trivial⟩
  refine Eq.trans ?_ ((gm_appLE _ _ _ z _).trans (H _ _ z _ hm).symm).symm
  rw [val_of α _ _ J ![J v.left, J (lift t v ≫ m).left] (fun k => by
    fin_cases k
    exacts [congrArg J (lift_left_snd t v), rfl])]
  rw [← comp_lift] at hm ⊢
  exact gm_stalk p.left _ z _ hm _
end Rel
end GlobalTheory.TransPullCompare
