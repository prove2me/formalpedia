-- Prove2me | Definitions.hex_e2.hex_d0.Def_HKOT23Verified_HKOT23ProjectedLS
-- name    : HKOT23Verified_HKOT23ProjectedLS
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:49:54.43935+00:00
-- url     : https://prove2.me/theorems/e2d0b8cb-ca2e-5d74-9711-24919c387cb9
-- statement:
--   Let $L\in\operatorname{Mat}_{d\times d}(\mathbb C)$ be Hermitian and let $\theta\in\mathbb R$. The already defined projected least-squares map, obtained in an orthonormal eigenbasis of $L$ by replacing every eigenvalue $\lambda_i$ with $\max(0,\lambda_i-\theta)$, is positive semidefinite:
--   $$\operatorname{projectedLS}(L,\theta)\succeq0.$$
--
--   This bundle contains the proof of that positivity statement and introduces no new estimator definition. The threshold is arbitrary here, so trace one is not asserted; the trace-normalizing threshold equation is a separate condition.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23ProjectedLS.lean, lines 20–29 (source module Solutions.HKOT23ProjectedLS). GKKT20, as cited in HKOT23 Section 2.1, https://arxiv.org/pdf/2302.14066v2, spectral threshold formula (29), also (11).

import Definitions.hex_a4.hex_09.Def_HKOT23Verified_Def_HKOT23_ProjectedLS
import Mathlib
section
set_option autoImplicit false
open scoped ComplexOrder
open scoped Matrix.Norms.L2Operator

namespace HKOT23.GKKT



theorem projectedLS_posSemidef {d : ℕ} (L : Matrix (Fin d) (Fin d) ℂ)
    (hL : L.IsHermitian) (threshold : ℝ) : (projectedLS L hL threshold).PosSemidef := by
  have hdiag : (Matrix.diagonal (fun i =>
      ((max 0 (hL.eigenvalues i-threshold) : ℝ) : ℂ))).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    exact_mod_cast le_max_left 0 (hL.eigenvalues i-threshold)
  unfold projectedLS
  simpa only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using
    hdiag.mul_mul_conjTranspose_same (hL.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)

















end HKOT23.GKKT

end


