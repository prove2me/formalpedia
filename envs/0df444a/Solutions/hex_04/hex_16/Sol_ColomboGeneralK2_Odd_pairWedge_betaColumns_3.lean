-- Prove2me | solution 3 for ColomboGeneralK2.Odd.pairWedge_betaColumns
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:23:09.73429+00:00
-- url     : https://prove2.me/submissions/33e9bed5-3fd5-4558-af0c-90ec059cb7b3

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open scoped BigOperators
noncomputable section
theorem solution {m : Nat} (r : Nat) (x : Fin (2 * m) → Real)
    (t : Real) (i j : Fin (2 * m)) :
    pairWedge (betaColumns r x) t i j = betaSkewKernel r x t i j := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold pairWedge; try unfold betaColumns; try unfold betaSkewKernel; first | rfl | omega | ring | norm_num | simp_all | grind)
