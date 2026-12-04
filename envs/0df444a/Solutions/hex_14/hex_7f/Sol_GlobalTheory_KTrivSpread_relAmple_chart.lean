-- Prove2me | solution 1 for GlobalTheory.KTrivSpread.relAmple_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:45:43.424414+00:00
-- url     : https://prove2.me/submissions/2e1dfbf0-8df2-4054-9d4f-0ae2c62e4e38

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_a9.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAwaySurjective
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_12.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InKIffTrivialTwist
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_99.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsClosedSubschemeTranslationKernel
import Definitions.hex_7e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivOfGeneric
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KTrivOfKTrivNonemptyOpenNormalCharZero
import Theorems.hex_de.hex_d4.Thm_GlobalTheory_GtBaseChange_lbIso_refl
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_b3.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_relAmple_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw GlobalTheory.UU
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KTrivSpread
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {φ : A'.left ⟶ A.left}
  {L : LB A.left}
variable [IsCommMonObj A] {R : Type} [CommRing R]
omit [IsCommMonObj A]
namespace GlobalTheory.KTrivSpread
theorem _root_.solution (j : Sp R ⟶ S) [IsOpenImmersion j] (g : S' ⟶ Sp R) (hL : L.IsLB) (hA : RelAmple A L) :
    RelAmple ((Over.pullback (g ≫ j)).obj A) (L.pull (pullback.fst A.hom (g ≫ j))) := by
  have hL' := pull_isLB hL (pullback.fst A.hom (g ≫ j))
  obtain ⟨w, hw⟩ := PolBaseChange.lbIso_refl hL'
  exact relAmple_pull (A' := (Over.pullback (g ≫ j)).obj A) (IsPullback.of_hasPullback _ _) hL hL'
    ((isGen_iff w).1 hw) j.opensRange (isAffineOpen_opensRange j) (fun y => ⟨g y, rfl⟩) hA
end GlobalTheory.KTrivSpread
