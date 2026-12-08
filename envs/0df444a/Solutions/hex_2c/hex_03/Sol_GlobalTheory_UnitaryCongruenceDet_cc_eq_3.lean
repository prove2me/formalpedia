-- Prove2me | solution 3 for GlobalTheory.UnitaryCongruenceDet.cc_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:33:52.763709+00:00
-- url     : https://prove2.me/submissions/d6687958-2135-4bf2-85fa-1fd6ba0280f7

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_54.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetEqOneUnitaryPrincipalCongruenceLevelThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD Polynomial
open GlobalTheory GlobalTheory.UnitaryCongruenceDet
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution (x : E) : cc x = ccHom E x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ccHom; first | rfl | ring | abel | norm_num | simp_all | grind)
