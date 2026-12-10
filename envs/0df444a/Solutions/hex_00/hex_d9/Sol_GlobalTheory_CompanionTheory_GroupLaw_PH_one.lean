-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GroupLaw.PH_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T12:49:14.00022+00:00
-- url     : https://prove2.me/submissions/2d0b6fb0-2927-478e-86b1-c7cab4d5c96b

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTripleRestrictCompositeInjectiveSecond
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_79.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BilinearStatementWithDescentHypotheses
import Theorems.hex_7d.hex_75.Thm_GlobalTheory_CompanionTheory_GroupLaw_base_hyp
import Theorems.hex_75.hex_79.Thm_GlobalTheory_CompanionTheory_GroupLaw_PH_comp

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
theorem _root_.solution {A : Over (Sp R)} [GrpObj A] (c : HH1 A.hom) : PH (1 : Y ⟶ A) c = 0 := by
  rw [Hom.one_def, PH_comp, base_hyp _ (PH η[A] c), map_zero]
end GlobalTheory.CompanionTheory.GroupLaw
