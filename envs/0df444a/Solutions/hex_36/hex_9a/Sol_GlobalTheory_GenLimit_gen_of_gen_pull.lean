-- Prove2me | solution 1 for GlobalTheory.GenLimit.gen_of_gen_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:50:07.413002+00:00
-- url     : https://prove2.me/submissions/0c851338-6b12-4ad7-97f9-89154d14283c

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
import Theorems.hex_9e.hex_6a.Thm_GlobalTheory_GenLimit_whiskerRight_transl
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GenLimit
variable {S : Scheme.{0}} (A : Over S)
variable [GrpObj A] (L : LB A.left)
namespace GlobalTheory.GenLimit
theorem _root_.solution {T T' : Over S} (a : T' ⟶ T) (x : T ⟶ A)
    (h : ∃ c : LB.Gen ((Out.translDiff A L x).pull (a ▷ A).left), c.IsGen) :
    ∃ c : LB.Gen (Out.translDiff A L (a ≫ x)), c.IsGen := by
  obtain ⟨c, hc⟩ := h
  have := gen_chartPull (chartPullIn L _ _ _) c hc
  rw [← funext (whiskerRight_transl A a x)] at this
  exact this
end GlobalTheory.GenLimit
