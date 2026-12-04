-- Prove2me | solution 1 for GlobalTheory.TransPullCompare.isNormPull_iff_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:46:11.160077+00:00
-- url     : https://prove2.me/submissions/4eef26bb-3e54-44f2-b352-73c8e0be344e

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
import Theorems.hex_e1.hex_6d.Thm_GlobalTheory_TransPullCompare_lift_left_snd
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_TransPullCompare_id_left_eq
import Theorems.hex_57.hex_4a.Thm_GlobalTheory_TransPullCompare_exists_pull_gen
import Theorems.hex_f5.hex_d6.Thm_GlobalTheory_VVRank_isTwistPull_of_sv
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_d1.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_twist_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
theorem _root_.solution (φ : A ⟶ A) (a b : ℤ) {T : Over X} (s : LB.Sec (LPow A L.L b T))
    (s' : LB.Sec (LPow A L.L a T)) : IsNormPull A L φ a b s s' ↔
      ∃ (α₀ : LB.Gen (LB.LinComb L.L (K := Fin 2) ![𝟙 A.left, φ.left] ![a, -b])) (α : TwoGen L.L (snd T A ≫ φ) a b),
        α₀.IsGen ∧ IsNormEnd A L φ a b α₀ ∧ α.IsGen ∧
        (∀ (W : Over X) (t : W ⟶ T) (v : W ⟶ A) (z : W.left) (J), Good L.L z J →
          val α (lift t v).left z J = val α₀ v.left z J) ∧
        IsTwistPull A L.L (endT A T φ) (snd T A ≫ φ) (lift_snd _ _) a b α s s' := by
  have hL := L.isLB
  constructor
  · rintro ⟨α₀, α, h₀, n₀, c, tw⟩
    obtain ⟨α', hα', hv⟩ := exists_pull_gen hL α₀ h₀ T
    refine ⟨α₀, α', h₀, n₀, hα', fun W t v z J hJ => by rw [hv _ _ z J hJ, lift_left_snd],
      VVRank.isTwistPull_of_sv A hL hα' fun y J hJ => (twist_val tw (𝟙 _) y hJ).trans ?_⟩
    rw [val_corr hJ c, val_pull hJ, hv _ _ y J hJ]
  · rintro ⟨α₀, α, h₀, n₀, -, hv, tw⟩
    refine ⟨α₀, α, h₀, n₀, corr_of_val hL fun y J hJ => ?_, tw⟩
    rw [val_pull hJ, Category.id_comp, id_left_eq, hv _ _ _ y J hJ]
end GlobalTheory.TransPullCompare
