-- Prove2me | solution 3 for ReciprocityTheory.AnForm.R.projectiveLineCoord_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:42:28.459515+00:00
-- url     : https://prove2.me/submissions/c6f073d6-89c4-4f6a-9015-8caadf9849b0

import Definitions.hex_4d.hex_41.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjectiveLineMultihomogClassify
import Definitions.hex_0f.hex_2f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjectiveLineHomogeneousLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial OnePoint
noncomputable section
theorem solution (x : OnePoint ℂ) : projLineAffineCoordinate 0 x = fun _ => x.elim 0 id := by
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
  | (try unfold projLineAffineCoordinate; try unfold x.elim; first | rfl | simp_all | ring | omega | grind | aesop)
