-- Prove2me | solution 2 for ReciprocityTheory.PGsh.rowSubst_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:52:51.137697+00:00
-- url     : https://prove2.me/submissions/06613c54-86e4-4af2-9d29-721d0ab8a5b6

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
