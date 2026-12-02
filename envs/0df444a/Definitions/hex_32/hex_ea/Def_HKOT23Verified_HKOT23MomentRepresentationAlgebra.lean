-- Prove2me | Definitions.hex_32.hex_ea.Def_HKOT23Verified_HKOT23MomentRepresentationAlgebra
-- name    : HKOT23Verified_HKOT23MomentRepresentationAlgebra
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-01T22:38:43.673755+00:00
-- url     : https://prove2.me/theorems/32eaa645-c392-58d4-a75c-97043e99b6e1
-- title:
--   Composition and identity laws for paired unitary moments
-- statement:
--   For a complex matrix $A$ and natural $k$, the paired moment matrix is the reordered tensor product of $k+1$ copies of $A$ and $k+1$ copies of its entrywise conjugate. This bundle proves the exact identities $$M_k(AB)=M_k(A)M_k(B),\qquad M_k(I)=I,$$ and the corresponding identities for the continuous operators on the Euclidean moment space. These proved identities provide the multiplication and identity fields required to package unitary moments as a group representation.
-- source:
--   Source-aligned supporting formalization for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and BHH16 Eq. (3) (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_0a.hex_1f.Def_HKOT23Verified_HKOT23MomentRepresentationNorm
import Definitions.hex_f7.hex_82.Def_HKOT23Verified_HKOT23TensorAlgebra
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23

/-- The paired-coordinate moment matrix is a reordered tensor product. -/
theorem tpeMomentMatrix_eq_kronecker {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    tpeMomentMatrix (k := k) A=
      (A.kronecker (A.map star)).kronecker
        ((IncoherentPurity.Adaptive.tensorPower A k).kronecker
          (IncoherentPurity.Adaptive.tensorPower (A.map star) k)) := by
  ext x y
  simp only [tpeMomentMatrix,Matrix.of_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,
    Matrix.map_apply,IncoherentPurity.Adaptive.tensorPower,Finset.prod_mul_distrib]

/-- The actual moment representation respects composition, as required for
BHH16's convolution-power identity (3). -/
theorem tpeMomentMatrix_mul {d k : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    tpeMomentMatrix (k := k) (A*B)=tpeMomentMatrix A*tpeMomentMatrix B := by
  have hc : (A*B).map star=A.map star*B.map star :=
    Matrix.map_mul (f := starRingEnd ℂ)
  simp only [tpeMomentMatrix_eq_kronecker,hc,GKKT.tensorPower_mul,Matrix.kronecker]
  rw [Matrix.mul_kronecker_mul,Matrix.mul_kronecker_mul,Matrix.mul_kronecker_mul]

theorem tpeMomentMatrix_one (d k : ℕ) :
    tpeMomentMatrix (k := k) (1 : Matrix (Fin d) (Fin d) ℂ)=1 := by
  rw [tpeMomentMatrix_eq_kronecker]
  have hc : (1 : Matrix (Fin d) (Fin d) ℂ).map star=1 :=
    Matrix.map_one star (star_zero ℂ) (star_one ℂ)
  simp only [hc,GKKT.tensorPower_one,Matrix.kronecker]
  simp only [Matrix.one_kronecker_one]

theorem unitaryMomentMap_mul (d k : ℕ)
    (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryMomentMap d k (U*V)=unitaryMomentMap d k U*unitaryMomentMap d k V := by
  change (Matrix.toEuclideanCLM (n := MomentIndex d k) (𝕜 := ℂ))
    (tpeMomentMatrix (k := k) (U.val*V.val))=_
  rw [tpeMomentMatrix_mul,map_mul]
  rfl

theorem unitaryMomentMap_one (d k : ℕ) : unitaryMomentMap d k 1=1 := by
  change (Matrix.toEuclideanCLM (n := MomentIndex d k) (𝕜 := ℂ))
    (tpeMomentMatrix (k := k) (1 : Matrix (Fin d) (Fin d) ℂ))=1
  rw [tpeMomentMatrix_one,map_one]

end HKOT23

end


