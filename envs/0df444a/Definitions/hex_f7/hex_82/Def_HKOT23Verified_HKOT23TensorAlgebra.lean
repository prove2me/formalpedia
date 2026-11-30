-- Prove2me | Definitions.hex_f7.hex_82.Def_HKOT23Verified_HKOT23TensorAlgebra
-- name    : HKOT23Verified_HKOT23TensorAlgebra
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-29T23:22:49.361126+00:00
-- url     : https://prove2.me/theorems/f7828e16-6e2d-4d13-94f9-f2e612d5039f
-- title:
--   Multiplicativity of tensor moments
-- statement:
--   This bundle supplies the proved multiplicativity identity for tensor powers: the tensor power of A B equals the product of the tensor powers of A and B. The proof is retained with the importable representation interface because it is required by the multiplication-preservation field of the moment homomorphism. It does not assert any ensemble convergence.
-- source:
--   Auxiliary formalization for HKOT23 Appendix C, Eqs. (110)–(111), and BHH16 Definition 1 and Eq. (3): https://arxiv.org/pdf/2302.14066v2 and https://arxiv.org/pdf/1208.0692v4. Finite-support and rounding assertions are derived supporting lemmas; they do not assert the BHH16 gap theorem.

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
section
set_option autoImplicit false
open scoped ComplexOrder

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (tensorPower)

theorem tensorPower_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (r : ℕ) :
    tensorPower (A*B) r=tensorPower A r*tensorPower B r := by
  classical
  ext i j
  simp only [tensorPower,Matrix.mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun q a => A (i q) a*B a (j q))







end HKOT23.GKKT

end


