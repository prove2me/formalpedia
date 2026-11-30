-- Prove2me | solution 1 for GlobalTheory.AnPairing.th_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:26:54.436793+00:00
-- url     : https://prove2.me/submissions/d9f08ab4-805b-417d-a270-85d00752d635

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
import Theorems.hex_ac.hex_9c.Thm_GlobalTheory_AnPairing_val_eq
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_FrameValue_genVal_cube_of_face
import Theorems.hex_02.hex_77.Thm_GlobalTheory_FrameValue_isLift_cube
import Theorems.hex_cc.hex_90.Thm_GlobalTheory_FrameValue_prod_thK
import Theorems.hex_dc.hex_a9.Thm_GlobalTheory_FrameValue_sum_three
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AnPairing
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open FrameValue TwistedTheta
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D : DegPre ℂ} [Module O D.X] {oa : D.OAct O} (d : GtDict D oa)
namespace GlobalTheory.AnPairing
theorem _root_.solution (a b c : Fin d.A.gB → ℂ) :
    (th D (T := 𝟙_ (Over (Sp ℂ))) pt (chartAt D.P.isLB) (d.u.ex a) (d.u.ex b) (d.u.ex c)).val =
      toStalk (fr d (a + b + c) * (fr d (a + b))⁻¹ * (fr d (a + c))⁻¹ * (fr d (b + c))⁻¹ * fr d a * fr d b * fr d c *
        (fr d 0)⁻¹) := by
  refine (val_eq D.P.isLB D.cub.isGen (isLift_cube d.u ![a, b, c])).trans (congrArg toStalk ?_)
  refine (congrArg₂ (· * ·) (genVal_cube_of_face D.P.isLB d.isAH D.cub.t D.cub.isGen (D.cub.face 0) ![a, b, c])
    (prod_thK fun I => fr d (∑ i ∈ I, ![a, b, c] i))).trans ((_root_.one_mul _).trans ?_)
  simp only [sum_three, Finset.sum_singleton, Finset.sum_empty, Matrix.cons_val]
end GlobalTheory.AnPairing
