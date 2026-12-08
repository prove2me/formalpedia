-- Prove2me | solution 3 for Formalism.InvariantFactorPaths.ColumnFamilies.qhDet_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:28.169555+00:00
-- url     : https://prove2.me/submissions/42f9d1e3-0949-4c7a-8ad2-b5f34dca8aad

import Definitions.hex_c2.hex_48.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_StatementH
import Definitions.hex_f1.hex_68.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_QhDetZpowMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies
variable {n : ℕ} {R : Type} [CommRing R]
theorem solution : ((qhDet R n : (GLCoord R n)ˣ) : GLCoord R n) = algebraMap _ _ (genMat R n).det := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold GLCoord; try unfold algebraMap; try unfold genMat; first | rfl | simp_all | ring | omega | grind | aesop)
