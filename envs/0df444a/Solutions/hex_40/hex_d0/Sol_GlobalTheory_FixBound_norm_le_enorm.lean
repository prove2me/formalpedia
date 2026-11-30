-- Prove2me | solution 1 for GlobalTheory.FixBound.norm_le_enorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:09:22.785386+00:00
-- url     : https://prove2.me/submissions/2648c7b5-3c7c-4a6c-bbfe-4f1615d6269b

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FixBound
namespace GlobalTheory.FixBound
theorem _root_.solution {R : Type} [NormedRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ‖A i j‖ ≤ enorm A := by
  unfold enorm
  calc ‖A i j‖ ≤ ∑ j', ‖A i j'‖ :=
        Finset.single_le_sum (f := fun j' => ‖A i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖A i' j'‖ :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
end GlobalTheory.FixBound
