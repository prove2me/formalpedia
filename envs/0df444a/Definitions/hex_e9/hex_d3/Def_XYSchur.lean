-- Prove2me | Definitions.hex_e9.hex_d3.Def_XYSchur
-- name    : XYSchur
-- status  : Definition
-- author  : @orz
-- created : 2026-12-15T21:18:39.406987+00:00
-- url     : https://prove2.me/theorems/e9d324cb-cf73-545b-a1aa-7271a7d11740
-- title:
--   Recursive dyadic approximation by Schur complements
-- statement:
--   For a real symmetric positive definite matrix of order $d$, the routine takes a target accuracy $a$, an exponent $h$ bounding the norms of the matrix and its inverse by $2^h$, and a lower bound on working precision. It sets a common dyadic grid, splits the indices into nearly equal halves, recursively approximates the leading inverse, rounds the resulting Schur complement and recurses on it. It rounds the reconstructed inverse back to the same grid.
--
--   In block notation the reconstruction uses
--
--   $$L=\begin{pmatrix}I&-UC\\0&I\end{pmatrix},\qquad L\operatorname{diag}(U,V)L^\top,$$
--
--   where $U$ and $V$ are the two approximate inverses and $C$ is the upper right block. Only the leaves take scalar reciprocals. This routine is used to approximate the projectors for the weighted least-squares iterations.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, p. 22, Appendix A.5, Claim A.1 and its proof. The definitions make the working precision and balanced split explicit.

import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Logic.Equiv.Fin.Basic

/-!
## Recursive dyadic inversion for X + Y sorting, Appendix A.5

The algorithm computes a rounded approximation of the inverse of a real
positive definite matrix. It takes the desired fractional accuracy `a`,
the bound `2^h` for the operator norms of the matrix and its inverse, and
the input precision `input`. All recursive calls use one dyadic grid.
-/

namespace XYSort.Projection
open Matrix

variable {ι κ : Type}

/-- Round to the nearest multiple of 2⁻ᵇ using the same tie rule everywhere. -/
noncomputable def roundDyadic (b : ℕ) (x : ℝ) : ℝ :=
  (round (x * 2^b) : ℝ) / 2^b

/-- Entrywise rounding, applicable to rectangular blocks and square matrices. -/
noncomputable def roundMatrix (b : ℕ) (A : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  A.map (roundDyadic b)

end XYSort.Projection

namespace XYSort.Schur
open Matrix Projection
noncomputable section

def depth (d : ℕ) := Nat.clog 2 d

/-- The per-level multiplier 3K is bounded by 2^(8+8(h+g+1)).
The extra g bits account for d in the operator rounding error. -/
def requiredBits (a h g : ℕ) :=
  a+4 + 4*(h+g+1) + g + (8+8*(h+g+1))*g

def dyadicBits (d a h input : ℕ) := max input (requiredBits a h (depth d))

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Y (C : Matrix ι κ ℝ) (J : Matrix κ κ ℝ) (U : Matrix ι ι ℝ) :=
  J - Cᵀ * U * C

def L (U : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks 1 (-(U*C)) 0 1

def middle (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks U 0 0 V

def combine (C : Matrix ι κ ℝ) (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ) :=
  L U C * middle U V * (L U C)ᵀ

/-- Invert the leading block, round the perturbed Schur complement before the
second call, then round the result of the exact three-factor product. -/
noncomputable def step (b : ℕ) (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (J : Matrix κ κ ℝ)
    (solve₁ : Matrix ι ι ℝ → Matrix ι ι ℝ) (solve₂ : Matrix κ κ ℝ → Matrix κ κ ℝ) :=
  let U := solve₁ A
  let W := roundMatrix b (Y C J U)
  roundMatrix b (combine C U (solve₂ W))

end

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

abbrev Halves (n : ℕ) := Fin (n/2) ⊕ Fin (n-n/2)

def splitIndex (n : ℕ) : Fin n ≃ Halves n :=
  (finCongr (show n = n/2+(n-n/2) by omega)).trans finSumFinEquiv.symm

def scalar (b : ℕ) {n : ℕ} (M : Square n) :=
  roundMatrix b (diagonal fun i => (M i i)⁻¹)

/-- At most r levels remain. Early leaves handle the smaller child
when the current order is odd. Both children retain the same dyadic grid. -/
def recurse (b : ℕ) : (r n : ℕ) → Square n → Square n
  | 0,_,M => scalar b M
  | r+1,n,M =>
    if n ≤ 1 then scalar b M else
      let e := splitIndex n
      let W := reindex e e M
      reindex e.symm e.symm
        (step b W.toBlocks₁₁ W.toBlocks₁₂ W.toBlocks₂₂
          (recurse b r (n/2)) (recurse b r (n-n/2)))

def solve (a h input : ℕ) {d : ℕ} (M : Square d) : Square d :=
  recurse (dyadicBits d a h input) (depth d) d M

end
end XYSort.Schur


