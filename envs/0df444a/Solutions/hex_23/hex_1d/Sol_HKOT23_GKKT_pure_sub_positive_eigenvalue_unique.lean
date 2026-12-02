-- Prove2me | solution 1 for HKOT23.GKKT.pure_sub_positive_eigenvalue_unique
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:35:53.799879+00:00
-- url     : https://prove2.me/submissions/a337d3c8-fe51-4ec9-9cec-ca7e4aa84d6d

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_60.hex_f4.Thm_HKOT23_GKKT_no_two_positive_eigenvectors
section
set_option autoImplicit false
open InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace HKOT23

theorem toEuclideanCLM_vecMulVec {d : ℕ}
    (u v : EuclideanSpace ℂ (Fin d)) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ))
      (Matrix.vecMulVec u.ofLp (star v.ofLp)) = rankOne ℂ u v := by
  ext x i
  change ((Matrix.vecMulVec u.ofLp (star v.ofLp)).mulVec x.ofLp) i =
    ((inner ℂ v x) • u).ofLp i
  simp [Matrix.vecMulVec,Matrix.mulVec,dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]





end HKOT23

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {d : ℕ}
    (u : EuclideanSpace ℂ (Fin d)) (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosSemidef)
    (hD : (Matrix.vecMulVec u.ofLp (star u.ofLp)-σ).IsHermitian) :
    ∀ i j : Fin d, 0 < hD.eigenvalues i → 0 < hD.eigenvalues j → i=j := by
  let D := Matrix.vecMulVec u.ofLp (star u.ofLp)-σ
  let T := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)) D
  have hq : ∀ z : EuclideanSpace ℂ (Fin d), inner ℂ u z=0 → (inner ℂ z (T z)).re ≤ 0 := by
    intro z huz
    have hn : 0 ≤ (inner ℂ z (((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)) σ) z)).re := by
      rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM,dotProduct_comm]
      exact (Complex.nonneg_iff.mp (hσ.dotProduct_mulVec_nonneg z.ofLp)).1
    dsimp only [T,D]
    rw [map_sub,ContinuousLinearMap.sub_apply,HKOT23.toEuclideanCLM_vecMulVec,
      InnerProductSpace.rankOne_apply,huz,zero_smul,zero_sub,inner_neg_right,Complex.neg_re]
    linarith
  have he (i : Fin d) : T (hD.eigenvectorBasis i)=
      (hD.eigenvalues i:ℂ) • hD.eigenvectorBasis i := by
    ext k
    change (D.mulVec (hD.eigenvectorBasis i).ofLp) k = _
    exact congrFun (hD.mulVec_eigenvectorBasis i) k
  intro i j hi hj
  by_contra hij
  exact HKOT23.GKKT.no_two_positive_eigenvectors T u (hD.eigenvectorBasis i) (hD.eigenvectorBasis j)
    (hD.eigenvectorBasis.norm_eq_one i) (hD.eigenvectorBasis.norm_eq_one j)
    (hD.eigenvectorBasis.orthonormal.inner_eq_zero hij)
    (hD.eigenvalues i) (hD.eigenvalues j) hi hj (he i) (he j) hq
