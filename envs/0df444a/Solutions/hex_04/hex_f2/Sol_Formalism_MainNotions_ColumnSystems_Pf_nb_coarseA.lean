-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.nb_coarseA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:47:51.431597+00:00
-- url     : https://prove2.me/submissions/e64cb717-3dd0-45cc-9d95-75289b627732

import Definitions.hex_2e.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SegmentBlockOfMonomial
import Definitions.hex_c1.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_BlockYZeroLeOfBound
import Theorems.hex_29.hex_17.Thm_Formalism_MainNotions_ColumnSystems_Pf_nb_key
import Theorems.hex_d2.hex_67.Thm_Formalism_MainNotions_ColumnSystems_Pf_nb_Ppos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT)) (ju : Fin (X.seg C0 CE1 CE2 j).t → ℕ) (jp : ℕ)
  (du : Fin (2 * segS X.TT j + 1) → ℕ) (A : MonH X)
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hp : 0 < X.p)
    (dz : ∀ i : Fin (segS X.TT j), (X.seg C0 CE1 CE2 j).P X.p i * (jE (X.seg C0 CE1 CE2 j) ju i.val + du (chW i)) +
      ∑ c, A ((topOdd X j i, true), c) = (X.seg C0 CE1 CE2 j).bTop i) (i : Fin (segS X.TT j)) :
    coarseA X.p (X.seg C0 CE1 CE2 j) (segmentBlockOfMonomial C0 CE1 CE2 X j ju jp du A) i =
      jE (X.seg C0 CE1 CE2 j) ju i.val + du (chW i) + z0A C0 CE1 CE2 X j A i + ∑ c, ezA C0 CE1 CE2 X j A i c := by
  have hP := nb_Ppos C0 CE1 CE2 X j hp i
  have h := nb_key _ _ (fun c => A ((topOdd X j i, true), c)) _ (dz i)
  show ((X.seg C0 CE1 CE2 j).bTop i - ∑ c, A ((topOdd X j i, true), c) % (X.seg C0 CE1 CE2 j).P X.p i) /
    (X.seg C0 CE1 CE2 j).P X.p i = _
  rw [h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hP, Fin.sum_univ_succ]
  unfold z0A ezA
  ring
end Formalism.MainNotions.ColumnSystems.Pf
