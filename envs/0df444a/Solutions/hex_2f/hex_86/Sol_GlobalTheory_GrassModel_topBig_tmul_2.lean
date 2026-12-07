-- Prove2me | solution 2 for GlobalTheory.GrassModel.topBig_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:24:06.958541+00:00
-- url     : https://prove2.me/submissions/2b89e1bd-16c4-4345-a309-755d9de6ae49

import Mathlib
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VecMulVecComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial TensorProduct
open GlobalTheory GlobalTheory.GrassModel
variable (n : ℕ)
theorem solution (x y : Ext n) : topBig n (x ⊗ₜ y) = topExt n x * topExt n y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
