-- Prove2me | solution 1 for GlobalTheory.VeryAmpleGrowth.top_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:43:22.910848+00:00
-- url     : https://prove2.me/submissions/5a433a6c-a585-4c5d-948e-f562507536a5

import Mathlib
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FiniteOfNotLinearIndependent
import Definitions.hex_22.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FinrankTotalDegreeImageGrowth
import Definitions.hex_5c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrdegEqOfLocallyIsStandardSmoothOfRelativeDimens
import Definitions.hex_fd.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFormEqHighPowerSectionStatement
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_a3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FiniteMonotoneGrowth
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_AbLaw_SecOnR_topEquiv_f
import Theorems.hex_5d.hex_f7.Thm_GlobalTheory_AbLaw_SecOn_topEquiv_f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.VeryAmpleGrowth
variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
namespace GlobalTheory.VeryAmpleGrowth
theorem _root_.solution {M : LB X} (k : M.ι) : (SecOnR.topEquiv f M 0).f k = 0 := by
  rw [SecOnR.topEquiv_f, SecOnR.coord_zero, map_zero]
end GlobalTheory.VeryAmpleGrowth
