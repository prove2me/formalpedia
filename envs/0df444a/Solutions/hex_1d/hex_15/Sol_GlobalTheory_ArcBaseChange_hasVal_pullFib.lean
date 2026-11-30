-- Prove2me | solution 1 for GlobalTheory.ArcBaseChange.hasVal_pullFib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:06:57.752792+00:00
-- url     : https://prove2.me/submissions/7d1729bf-fa6c-4fb2-824a-0e22e45bf003

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcGenericFibrePointsBaseChange
import Theorems.hex_d2.hex_6e.Thm_GlobalTheory_ArcBaseChange_chart_iff
import Theorems.hex_de.hex_ed.Thm_GlobalTheory_ArcBaseChange_sval_pullFib

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ArcBaseChange
open GlobalTheory.FieldBaseChange GlobalTheory.Points
variable {K F : Type} [Field K] [Field F] {S : Scheme.{0}} (G : Over S) (y : Sp K ⟶ S) (f : K →+* F)
variable {G y}
namespace GlobalTheory.ArcBaseChange
theorem _root_.solution {L : LB G.left} {m : ℕ} {s : SecP L (pullback.fst G.hom y) m} {x : Over.mk y ⟶ G}
    {τ : L.ι → K} {r : K} (h : HasVal s (fib x) τ r) :
    HasVal (show SecP L _ m from pullFib f L m s) (fib (toSmall y f ≫ x)) (fun j => f (τ j)) (f r) := fun j hj => by
  rw [sval_pullFib f s x j hj, h j ((chart_iff f L x j).1 hj), map_mul, map_pow]
end GlobalTheory.ArcBaseChange
