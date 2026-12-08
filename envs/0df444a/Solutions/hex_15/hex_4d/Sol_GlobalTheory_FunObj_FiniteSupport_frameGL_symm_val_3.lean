-- Prove2me | solution 3 for GlobalTheory.FunObj.FiniteSupport.frameGL_symm_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:12:37.057961+00:00
-- url     : https://prove2.me/submissions/b74e569f-6bf9-41d3-93ee-8e0bca811215

import Mathlib
import Definitions.hex_16.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FlatTensorVacuum
import Definitions.hex_e9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharEqOneOfOpENeZero
import Definitions.hex_17.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiUnipotentEqProdRootExchange
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnfSupportOfNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.FiniteSupport
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.RootEx GlobalTheory.RootEx.Supp GlobalTheory.RootEx.FJUnipotent
variable {k : Type} [Field k] {a c b : ℕ}
theorem solution (h : a + c = b) (g : GL (Fin a ⊕ Fin c) k) :
    ((frameGL h).symm g).val = g.val.submatrix (frame h).symm (frame h).symm := by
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
  | (try unfold frameGL; try unfold symm; try unfold val; first | rfl | simp_all | ring | omega | grind | aesop)
