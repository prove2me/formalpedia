-- Prove2me | solution 1 for GlobalTheory.EndAlg.isUnit_gs_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:44:50.602182+00:00
-- url     : https://prove2.me/submissions/a9f59c1a-7e09-46c3-b2c7-befc357aaa54

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_2c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OpenEqTopOfContainsSpecialPartUniversallyClosedStatement
import Definitions.hex_01.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomogeneousFormSectionsEqZeroOfThickeningsStatement
import Definitions.hex_5e.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMorphismToProjectiveOfRankOneSectionsStatement
import Definitions.hex_a1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSectionLinearCombinationOfCompatibleThickeStatement
import Definitions.hex_7a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompatibleGeneratingSectionsAllThickeningsStatement
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEndomorphismAlgebraisingThickenings
import Theorems.hex_78.hex_88.Thm_GlobalTheory_AffineThickening_Lifts_preimage_basicOpen
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_35.hex_94.Thm_GlobalTheory_IsRatioFamily_gs_eq
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EndAlg
variable {X X' : Scheme.{0}} {κ : Type}
namespace GlobalTheory.EndAlg
theorem _root_.solution (r : X' ⟶ X) (z : X') (U : X.Opens) (h : r z ∈ U) (a : Γ(X, U)) :
    IsUnit (gs r z U a) ↔ r z ∈ X.basicOpen a := by
  rw [gs_eq r z U h a]
  refine (X'.mem_basicOpen (U := r ⁻¹ᵁ U) ((r.app U).hom a) z h).symm.trans ?_
  rw [← Scheme.Hom.preimage_basicOpen]
  rfl
end GlobalTheory.EndAlg
