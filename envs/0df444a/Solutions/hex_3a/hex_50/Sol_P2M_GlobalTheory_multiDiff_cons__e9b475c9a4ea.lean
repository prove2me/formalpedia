-- Prove2me | solution 1 for P2M_GlobalTheory_multiDiff_cons__e9b475c9a4ea
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T10:12:18.816804+00:00
-- url     : https://prove2.me/submissions/618d0b74-778b-45be-98c3-cd12699ce0a7

import Mathlib
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Theorems.hex_98.hex_6e.Thm_GlobalTheory_shiftAct_diffElt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Finset
variable {G M : Type*} [AddCommGroup G] [AddCommGroup M]
namespace GlobalTheory
theorem _root_.solution {d : ℕ} (a : G) (g : Fin d → G) (φ : G → M) :
    multiDiff (Fin.cons a g : Fin (d + 1) → G) φ = multiDiff g (bwdDiff a φ) := by
  simp only [multiDiff_eq_shiftAct, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [mul_comm, map_mul, Module.End.mul_apply, shiftAct_diffElt]
end GlobalTheory
