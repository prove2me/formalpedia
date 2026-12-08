-- Prove2me | solution 3 for QEC.Semantics.Qudit.finrank_quditRegister_eq_prod_dimensions
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:08:23.011327+00:00
-- url     : https://prove2.me/submissions/f25e5225-7de6-4888-8f16-bc73037a9e34

import Definitions.hex_55.hex_cb.Def_QEC_Semantics_Entropy_FiniteDimensional
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Definitions.hex_fc.hex_b2.Def_QEC_Semantics_Entropy_QuditBounds
set_option autoImplicit false
universe u
open QEC
open QEC.Semantics
open scoped BigOperators ComplexOrder
noncomputable section
open QEC.Semantics.Qudit
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution (q : ι -> Nat) :
    Module.finrank Complex (QuditRegister q) = ∏ i, q i := by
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
  | (try unfold Module.finrank; try unfold QuditRegister; first | rfl | ring | abel | norm_num | simp_all | grind)
