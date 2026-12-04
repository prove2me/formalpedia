-- Prove2me | Definitions.hex_7f.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PicardClassTrivialBySeesaw
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PicardClassTrivialBySeesaw
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T17:52:24.738351+00:00
-- url     : https://prove2.me/theorems/7f3cb98f-1607-5fd5-9961-407d65dde81d
-- title:
--   Picard Class Trivial By Seesaw
-- statement:
--   Definitions and structural lemmas for Picard Class Trivial By Seesaw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PicardClassTrivialBySeesaw.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_ab.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqSingleOfIsUnitCoeff
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDescendThrough
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGroupQuotientPullback
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_65.hex_d8.Thm_ReciprocityTheory_PGsh_Up_FrobeniusGroupField_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CechPic
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.CompanionTheory.TorusPic
open GlobalTheory.UU GlobalTheory.UU.PackageDescent
section Ratio
variable {X Y Z : Scheme.{0}} {K : Type} [Fintype K]
end Ratio
section Points
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G Y : Over S} [GrpObj G]
def act (i : splitTorus S X ⟶ G) (Y : Over S) : splitTorus S X ⊗ (G ⊗ Y) ⟶ G ⊗ Y :=
  lift ((fst _ _ ≫ i) * (snd _ _ ≫ fst G Y)) (snd _ _ ≫ snd G Y)
def sec (G : Over S) (y₀ : 𝟙_ (Over S) ⟶ Y) : G ⟶ G ⊗ Y := lift (𝟙 G) (toUnit G ≫ y₀)
variable [Module.Free ℤ X] {X' : Scheme.{0}}
end Points
section Main
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G B Y : Over S} [GrpObj G]
abbrev proj (q : G ⟶ B) (Y : Over S) : G ⊗ Y ⟶ B ⊗ Y := lift (fst G Y ≫ q) (snd G Y)
end Main
end GlobalTheory.CompanionTheory.TorusPic


