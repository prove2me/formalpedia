-- Prove2me | solution 1 for GlobalTheory.ArcPoint.coord_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:25:47.079696+00:00
-- url     : https://prove2.me/submissions/7feef8b1-560b-4af9-9964-864c70a7e4f5

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_e2.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFieldOfValues
import Definitions.hex_69.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcTorsionValuesNormsIntegralPositive
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePointsStatement
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcSeriesIntegralAlgebraicOverPowerSeriesStatement
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsObjectWithThetaPointOfDegenerationSeriesStatement
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPointsAllPrimePowerLevelsOfSingleObjectStatement
import Definitions.hex_94.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesAlgebraicClosureCompatibleStatement
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionPolarizedCMObjectExtendsAlgClosedStatement
import Definitions.hex_0a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionObjectExistsUniqueModuliPointStatement
import Definitions.hex_05.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsExtendValuation
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_82.hex_52.Thm_GlobalTheory_T_thetaCoordinates_exist_unique_separate_points


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.ArcPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {K : Type} [Field K] [CharZero K]
namespace GlobalTheory.ArcPoint
theorem _root_.solution (hL : Laws) (o : Full D K) {m : ℕ} (hm : Odd m) {z : baseOver (Sp K) ⟶ o.P.A} {v v' : D.La → K}
    (s : Kˣ) (hs : ∀ x, v x = s * v' x) (h : o.Coord m z v) : o.Coord m z v' := by
  haveI := o.closed
  have hc := GlobalTheory.T.thetaCoordinates_exist_unique_separate_points hL K _ o.P (𝟙 _) m hm (Nat.cast_ne_zero.2 hm.pos.ne') _
    (o.I.ev (m ^ 2)) fun x => (o.I.onto _ (pow_pos hm.pos 2) _).2 ⟨x, rfl⟩
  refine (hc.2.1 z _ _ h).2 ⟨s⁻¹, funext fun x => ?_⟩
  rw [Pi.smul_apply, hs, smul_eq_mul, Units.inv_mul_cancel_left]
end GlobalTheory.ArcPoint
