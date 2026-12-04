-- Prove2me | solution 1 for GlobalTheory.TransPullCompare.Rel.germ_isoVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:56:54.568787+00:00
-- url     : https://prove2.me/submissions/16efac5f-24f5-4604-8081-d72ab16aed2c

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
import Theorems.hex_e1.hex_6d.Thm_GlobalTheory_TransPullCompare_lift_left_snd
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
theorem _root_.solution (h : Rel α w) (hα : α.IsGen) {W : Over X} (t : W ⟶ T) (v u : W ⟶ A) (hu : lift t v ≫ f = u)
    (i j : L.ι) (hi : Lands L v i) (hj : Lands L u j) (z : W.left) {J} (hJ : Good L z J) :
    gm (𝟙 _) z ⊤ (isoVal w t v u hu i j hi hj) = tr L v z i J ^ a * tr L u z j J ^ (-b) * val α (lift t v).left z J := by
  obtain ⟨rfl, H⟩ := h
  have hm : (lift t v).left z ∈ LB.wchart L ![(snd T A).left, m.left] ![i, j] := (mem_div_iff (a := a) (b := b) _ _).1
    ⟨Lands.le_wchart (lift_snd t v) hi trivial, Lands.le_wchart hu hj trivial⟩
  refine ((gm_appLE _ _ _ z _).trans (H _ _ z ![i, j] hm).symm).trans
    ((gen_trans hα _ z hm (hJ.mem _ _)).trans (congrArg (· * _) ?_))
  subst hu
  exact (Fin.prod_univ_two _).trans (congrArg₂ (· * ·)
    (congrArg (fun q => gm q z (L.U i ⊓ L.U (J q)) (L.g i (J q)) ^ a) (lift_left_snd t v)) rfl)
end Rel
end GlobalTheory.TransPullCompare
