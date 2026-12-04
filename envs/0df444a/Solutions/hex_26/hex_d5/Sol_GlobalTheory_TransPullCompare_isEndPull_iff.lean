-- Prove2me | solution 1 for GlobalTheory.TransPullCompare.isEndPull_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:34:07.551901+00:00
-- url     : https://prove2.me/submissions/cba183f3-2230-4410-ab85-08bce0805a11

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
import Theorems.hex_cd.hex_a6.Thm_GlobalTheory_TransPullCompare_exists_rel_gen
import Theorems.hex_ee.hex_96.Thm_GlobalTheory_TransPullCompare_Rel_isGen_iff
import Theorems.hex_e1.hex_6d.Thm_GlobalTheory_TransPullCompare_lift_left_snd
import Theorems.hex_32.hex_5a.Thm_GlobalTheory_TransPullCompare_Rel_twist_iff
import Theorems.hex_e8.hex_80.Thm_GlobalTheory_TransPullCompare_Rel_norm_iff
import Theorems.hex_78.hex_a5.Thm_GlobalTheory_TransPullCompare_isNormEnd_iff
import Theorems.hex_57.hex_4a.Thm_GlobalTheory_TransPullCompare_exists_pull_gen
import Theorems.hex_61.hex_b5.Thm_GlobalTheory_TransPullCompare_exists_norm_gen
import Theorems.hex_3b.hex_e1.Thm_GlobalTheory_TransPullCompare_isNormPull_iff_gen
import Theorems.hex_37.hex_49.Thm_GlobalTheory_TransPullCompare_isEndPull_of_isNormPull
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_fb.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
variable [GrpObj A] [IsCommMonObj A] (L : RigLB A)
namespace GlobalTheory.TransPullCompare
theorem _root_.solution (φ : A ⟶ A) [IsMonHom φ] (a b : ℤ) {T : Over X}
    (hp : Function.Surjective (fst T A).left.appTop.hom)
    (hβ : ∃ β : LB.Gen (LB.LinComb L.L (K := Fin 2) ![𝟙 A.left, φ.left] ![a, -b]), β.IsGen)
    (s : LB.Sec (LPow A L.L b T)) (s' : LB.Sec (LPow A L.L a T)) :
    IsEndPull L φ a b s s' ↔ IsNormPull A L φ a b s s' := by
  have hL := L.isLB
  refine ⟨fun ⟨w, n, c⟩ => ?_, isEndPull_of_isNormPull L φ a b⟩
  obtain ⟨β, hβ⟩ := hβ
  obtain ⟨α₀, h₀, n₀⟩ := exists_norm_gen φ a b β hβ
  obtain ⟨α', hα', hv⟩ := exists_pull_gen hL α₀ h₀ T
  obtain ⟨α, r⟩ := exists_rel_gen rfl w
  have hα := r.isGen_iff.2 n.1
  refine (isNormPull_iff_gen L φ a b s s').2 ⟨α₀, α, h₀, n₀, hα, fun W t v z J hJ => ?_, (r.twist_iff hL hα s s').2 c⟩
  rw [gen_unique hL (fst T A).left (lift (𝟙 T) (1 : T ⟶ A)).left
    (congrArg (fun q => q.left) (lift_fst _ _ : lift (𝟙 T) (1 : T ⟶ A) ≫ _ = _)) hp hα hα' (fun y I hI => by
      rw [(r.norm_iff hα).2 n T _ y I hI, hv _ _ y I hI, lift_left_snd, (isNormEnd_iff α₀).1 n₀ T y I hI]) _ _ z J hJ,
    hv _ _ z J hJ, lift_left_snd]
end GlobalTheory.TransPullCompare
