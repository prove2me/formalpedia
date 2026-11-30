-- Prove2me | solution 1 for GlobalTheory.ClassFin.tpow_mul_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:19:35.522141+00:00
-- url     : https://prove2.me/submissions/016706e5-1ba1-49cf-8801-17bc294fdabf

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R]
omit [DecidableEq ι]
namespace GlobalTheory.ClassFin
theorem _root_.solution (n : ℕ) (y z : Matrix ι ι R) : tpow n (y * z) = tpow n y * tpow n z := by
  classical
  ext b c
  simp only [tpow, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]
end GlobalTheory.ClassFin
