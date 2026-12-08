-- Prove2me | Definitions.hex_4b.hex_b8.Def_UncloneableBit_UnitaryGeometry
-- name    : UncloneableBit_UnitaryGeometry
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:16.240403+00:00
-- url     : https://prove2.me/theorems/4bb8ab50-ca10-5c40-b755-a448c665786e
-- title:
--   $M_d(\mathbb C)\cong\mathbb R^{2d^2}$ with the Frobenius metric, $\mathcal U(d)$ as a surface in it, and polynomials in the entries of $U$ and $\overline U$
-- statement:
--   - $M_d(\mathbb C)$ is identified with $\mathbb R^{2d^2}$ (Euclidean space indexed by $(i,j,t)$, $t\in\{0,1\}$) through the real and imaginary parts of the entries; the Euclidean norm is the Frobenius norm $(\operatorname{Re}\operatorname{Tr}A^\dagger A)^{1/2}$. $\mathcal U(d)$ is its image of the unitary matrices.
--   - A **polynomial in the entries of $U$ and $\overline U$** is a complex polynomial $p$ in the $2d^2$ variables $u_{ij}$, $\bar u_{ij}$, evaluated at $u_{ij}=U_{ij}$, $\bar u_{ij}=\overline{U_{ij}}$; its degree is the total degree of $p$.
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Lemma 7, p. 9; Lemma 11, p. 11

import Mathlib
import Definitions.hex_bf.hex_90.Def_UncloneableBit_Quantum

set_option autoImplicit false

open Matrix MeasureTheory

/-!
Geometry and function spaces on `U(d)` used in Section 1.2 of Bhattacharyya–Broadbent–Culf,
arXiv:2603.08916v2 (Lemmas 7 and 11, pp. 9, 11): the Euclidean coordinates of `M_d(ℂ) ≅ ℝ^{2d²}`
and polynomials in the entries of `U` and `Ū`.
-/

namespace UncloneableBit

/-- `M_d(ℂ) ≅ ℝ^{2d²}` as a Euclidean space: the real and imaginary parts of the entries. The
Euclidean norm of `matToEuc A` is the Frobenius norm `(Re Tr(A†A))^{1/2}`, so the Hausdorff measures
of `EuclideanSpace ℝ (Fin d × Fin d × Fin 2)` are those of `M_d` with its Frobenius metric. -/
noncomputable def matToEuc (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    EuclideanSpace ℝ (Fin d × Fin d × Fin 2) :=
  (WithLp.equiv 2 (Fin d × Fin d × Fin 2 → ℝ)).symm
    fun p => if p.2.2 = 0 then (A p.1 p.2.1).re else (A p.1 p.2.1).im

/-- `U(d)` as a subset of `M_d(ℂ) ≅ ℝ^{2d²}` (the "`d²`-dimensional surface in `M_d`" of
Lemma 7, p. 9). -/
noncomputable def unitarySurface (d : ℕ) : Set (EuclideanSpace ℝ (Fin d × Fin d × Fin 2)) :=
  matToEuc d '' (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ))

/-- Evaluation of a polynomial `p` in the `2d²` variables `U_ij` (`Sum.inl (i, j)`) and
`conj(U_ij)` (`Sum.inr (i, j)`) at the matrix `U`: "a polynomial in the entries of `U` and `Ū`"
(Lemma 11, p. 11). -/
noncomputable def evalUUbar {d : ℕ} (p : MvPolynomial ((Fin d × Fin d) ⊕ (Fin d × Fin d)) ℂ)
    (U : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  MvPolynomial.eval (Sum.elim (fun ij => U ij.1 ij.2) (fun ij => star (U ij.1 ij.2))) p

end UncloneableBit


