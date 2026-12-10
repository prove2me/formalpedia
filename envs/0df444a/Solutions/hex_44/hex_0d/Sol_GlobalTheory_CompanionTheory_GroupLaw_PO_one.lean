-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GroupLaw.PO_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T14:48:47.67301+00:00
-- url     : https://prove2.me/submissions/7d732598-9d59-4e29-83e5-a4f32cfda8a0

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTripleRestrictCompositeInjectiveSecond
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_79.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BilinearStatementWithDescentHypotheses
import Theorems.hex_94.hex_f9.Thm_GlobalTheory_CompanionTheory_GroupLaw_base_first_cohomology_zero
import Theorems.hex_09.hex_f4.Thm_GlobalTheory_CompanionTheory_GroupLaw_PO_comp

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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj KaehlerDifferential
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GroupLaw
variable {R : Type} [CommRing R]
variable {Y Z W : Over (Sp R)}
namespace GlobalTheory.CompanionTheory.GroupLaw
theorem _root_.solution {A : Over (Sp R)} [GrpObj A] (c : HO1 A.hom) : PO (1 : Y ⟶ A) c = 0 := by
  rw [Hom.one_def, PO_comp, base_first_cohomology_zero _ (PO η[A] c), map_zero]
end GlobalTheory.CompanionTheory.GroupLaw
