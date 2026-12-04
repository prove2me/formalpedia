-- Prove2me | solution 1 for GlobalTheory.GenericPoints.sval_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:00:11.485459+00:00
-- url     : https://prove2.me/submissions/15ceb9d9-88b9-4521-a775-dec5721ed309

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsChartLoc
import Theorems.hex_89.hex_e7.Thm_GlobalTheory_GenericPoints_le_wchart
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
    {j : L.ι} (hj : ⊤ ≤ (y ≫ p) ⁻¹ᵁ L.U j) :
    ArcPts.sval (L := L) (p := p) (m := m) (c • s : SecOver π _) y j = c * ArcPts.sval (L := L) (p := p) (m := m) s y j := by
  refine (valR_mul y _ (le_wchart hj) (Out.resTop _ (Out.scal π c)) _).trans (congrArg (· * _) ?_)
  refine (valR_res y le_top (le_wchart hj) _).trans ((valR_comp y π ⊤ _).symm.trans ?_)
  rw [hy, ← Spec.map_id]
  exact valR_specMap (A := CommRingCat.of R) (𝟙 _) c
end GlobalTheory.GenericPoints
