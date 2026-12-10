-- Prove2me | solution 1 for GlobalTheory.UPel.HT.MoritaChar0.finrank_F_algO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T09:18:30.804811+00:00
-- url     : https://prove2.me/submissions/31ec354a-3c06-439e-9fcf-ed2d6c51fd79

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_23.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTensorOrderAlgEquivMatrixCharZero
import Theorems.hex_0c.hex_30.Thm_GlobalTheory_UPel_HT_Datum_finrank_algO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.MoritaChar0
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
attribute [local instance] algebraFAlgO
namespace GlobalTheory.UPel.HT.MoritaChar0
theorem _root_.solution : Module.finrank D.F D.algO = D.m ^ 2 := by
  have h := Module.finrank_mul_finrank ℚ D.F D.algO
  rw [D.finrank_algO, mul_comm (D.m ^ 2)] at h
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h
end GlobalTheory.UPel.HT.MoritaChar0
