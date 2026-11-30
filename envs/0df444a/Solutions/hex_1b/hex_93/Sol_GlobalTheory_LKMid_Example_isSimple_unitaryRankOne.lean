-- Prove2me | solution 1 for GlobalTheory.LKMid.Example.isSimple_unitaryRankOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:46:44.316217+00:00
-- url     : https://prove2.me/submissions/ab7dc81d-9b54-4946-b388-d2e81273b176

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b2.hex_4c.Thm_GlobalTheory_LKTrip_Example_a_ex_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid
open GlobalTheory.LKMid.Example
open GlobalTheory.LKTrip.Example
namespace GlobalTheory.LKMid.Example
theorem _root_.solution : IsSimple (ex 1 one_ne_zero) := by
  refine ⟨fun x hx => ?_, a_ex_one⟩
  have key : ∀ y : Matrix (Fin 1) (Fin 1) QI, y ≠ 0 → IsUnit y := by
    intro y hy
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
    refine isUnit_iff_ne_zero.2 fun h => hy ?_
    ext i j
    rw [Subsingleton.elim i default, Subsingleton.elim j default, h]
    rfl
  exact key x hx
end GlobalTheory.LKMid.Example
