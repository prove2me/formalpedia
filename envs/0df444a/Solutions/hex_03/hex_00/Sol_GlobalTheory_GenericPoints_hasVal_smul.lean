-- Prove2me | solution 1 for GlobalTheory.GenericPoints.hasVal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:33:18.150358+00:00
-- url     : https://prove2.me/submissions/8fd1b02c-8e02-4687-90be-331aab88da97

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsChartLoc
import Theorems.hex_26.hex_03.Thm_GlobalTheory_GenericPoints_sval_smul
import Theorems.hex_05.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sval_smul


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
open GlobalTheory GlobalTheory.GenericPoints
open GlobalTheory.FieldBaseChange GlobalTheory.Points GlobalTheory.TuplePoint
variable {R K : Type} [CommRing R] [IsLocalRing R] [Field K] {Y Z : Scheme.{0}} {L : LB Z}
omit [IsLocalRing R]
namespace GlobalTheory.GenericPoints
theorem _root_.solution {p : Y ⟶ Z} {m : ℕ} (π : Y ⟶ Sp R) (c : R)
    (s : SecOver π (LB.LinComb L (K := Fin 1) (fun _ => p) (fun _ => (m : ℤ)))) (y : Sp R ⟶ Y) (hy : y ≫ π = 𝟙 _)
    {τ : L.ι → R} {r : R} (h : HasVal (L := L) (p := p) (m := m) s y τ r) :
    HasVal (L := L) (p := p) (m := m) (c • s : SecOver π _) y τ (c * r) := fun j hj => by
  rw [sval_smul π c s y hy hj, h j hj, _root_.mul_assoc]
end GlobalTheory.GenericPoints
