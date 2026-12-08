-- Prove2me | solution 3 for ReciprocityTheory.PGsh.rowSubst_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:39.771634+00:00
-- url     : https://prove2.me/submissions/68e841ac-d129-4730-9968-10dbc3859a15

import Definitions.hex_e0.hex_04.Def_ReciprocityTheory_DualLattices_FischerSmulRight
import Definitions.hex_60.hex_11.Def_ReciprocityTheory_DualLattices_ConstantCoeffRowSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
open ReciprocityTheory ReciprocityTheory.PGsh
variable {ν : ℕ} {ι : Type*}
theorem solution (g : Matrix (Fin ν) (Fin ν) ℂ) (c : ℂ) :
    rowSubst g (C c : MvPolynomial (Fin ν × ι) ℂ) = C c := by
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
  | (try unfold MvPolynomial; first | rfl | omega | ring | norm_num | simp_all | grind)
