-- Prove2me | solution 1 for Formalism.IndefR.Eqv.KerDiag.entry_sq_le_qdist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:58:29.478715+00:00
-- url     : https://prove2.me/submissions/a587ae09-1cf9-474a-b837-fb599d88ee26

import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Metric Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace Formalism.IndefR.Eqv.KerDiag
theorem _root_.solution (m : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖m i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 ≤ qdist m := by
  have e : ‖m i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 =
      (m i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j).re ^ 2 + (m i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [e]
  unfold qdist
  calc _ ≤ ∑ j', ((m i j' - (1 : Matrix (Fin n) (Fin n) ℂ) i j').re ^ 2 +
        (m i j' - (1 : Matrix (Fin n) (Fin n) ℂ) i j').im ^ 2) :=
        Finset.single_le_sum (f := fun j' => (m i j' - (1 : Matrix (Fin n) (Fin n) ℂ) i j').re ^ 2 +
          (m i j' - (1 : Matrix (Fin n) (Fin n) ℂ) i j').im ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ j', ((m i' j' - (1 : Matrix (Fin n) (Fin n) ℂ) i' j').re ^ 2 +
          (m i' j' - (1 : Matrix (Fin n) (Fin n) ℂ) i' j').im ^ 2)) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          (Finset.mem_univ i)
end Formalism.IndefR.Eqv.KerDiag
