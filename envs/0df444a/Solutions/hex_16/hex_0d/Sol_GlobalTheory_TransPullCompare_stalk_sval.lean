-- Prove2me | solution 1 for GlobalTheory.TransPullCompare.stalk_sval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:57:48.355851+00:00
-- url     : https://prove2.me/submissions/36e9c8a1-3fd4-4e6e-afbd-0f67519e01b8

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
import Theorems.hex_3d.hex_4c.Thm_GlobalTheory_TransPullCompare_gs_appLE
import Theorems.hex_8b.hex_31.Thm_GlobalTheory_TransPullCompare_gs_stalk
import Theorems.hex_e1.hex_6d.Thm_GlobalTheory_TransPullCompare_lift_left_snd
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_MulFinite_gs_appLE
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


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
theorem _root_.solution {k : ℤ} (s : LB.Sec (PowOver L k T)) {W W' : Over X} (p : W' ⟶ W) (z : W'.left)
    {J : (W.left ⟶ A.left) → L.ι}
    (t : W ⟶ T) (v : W ⟶ A) {t' : W' ⟶ T} {v' : W' ⟶ A} (ht : p ≫ t = t') (hv : p ≫ v = v')
    (hi : Lands L v' (J v.left)) :
    (p.left.stalkMap z).hom (sval s (lift t v).left (p.left z) J) = gs (𝟙 _) z ⊤ (secVal s t' v' _ hi) := by
  subst ht hv
  have hm := Lands.le_wchart (lift_snd (p ≫ t) (p ≫ v)) hi (show z ∈ (⊤ : W'.left.Opens) from trivial)
  refine Eq.trans ?_ (gs_appLE _ _ _ z _).symm
  rw [sval_of s _ _ J (fun _ => J v.left) (fun k => congrArg J (lift_left_snd t v))]
  rw [← comp_lift] at hm ⊢
  exact gs_stalk p.left _ z _ hm _
end GlobalTheory.TransPullCompare
