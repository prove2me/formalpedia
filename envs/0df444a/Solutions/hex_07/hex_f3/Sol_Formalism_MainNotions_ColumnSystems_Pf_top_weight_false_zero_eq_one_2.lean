-- Prove2me | solution 2 for Formalism.MainNotions.ColumnSystems.Pf.top_weight_false_zero_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:24.299594+00:00
-- url     : https://prove2.me/submissions/13d559a7-2f6a-4bdd-8269-077648fb728d

import Mathlib
import Definitions.hex_cb.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDVariableLastEqTopEnd
import Definitions.hex_9d.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopWeightFalseZeroEqOne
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
theorem solution (X : Loc) (t : X.TT) : tgWN X ((t, false), 0) = 1 := by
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
  | (try unfold tgWN; try unfold false; first | rfl | simp_all | ring | omega | grind | aesop)
