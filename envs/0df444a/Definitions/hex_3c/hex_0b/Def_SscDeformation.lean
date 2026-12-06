-- Prove2me | Definitions.hex_3c.hex_0b.Def_SscDeformation
-- name    : SscDeformation
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:52:52.295037+00:00
-- url     : https://prove2.me/theorems/3c0b86e2-cfe3-55d7-8695-e6b34f3b4a48
-- title:
--   Cauchy polynomials and the multilinear contraction deformation
-- statement:
--   The grid numerator, rational normalized matrix entries and multilinear selectors define the deformation used in the proof of the quantitative tensor contraction theorem.

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs

namespace Ssc.D1

/-- Unnormalized Lagrange numerator with the indicated factor omitted. -/
noncomputable def numerator (S : Finset ℤ) (omitNode : ℤ) : Polynomial ℚ :=
  (S.erase omitNode).prod (fun u => Polynomial.X - Polynomial.C (u:ℚ))

/-- This denominator is the derivative of the grid polynomial at its zero node. -/
noncomputable def cauchyWeight (S : Finset ℤ) (displacement : ℤ) : Polynomial ℚ :=
  Polynomial.C ((numerator S 0).eval 0)⁻¹ * numerator S displacement

def selector {R : Type} [CommRing R] (b : Bool) (z : R) : R := if b then z else 1-z

/-- The source's deformed contraction, after evaluating its Cauchy matrix at one parameter. -/
def deformation {R : Type} [CommRing R] {n : ℕ} (A B : (Fin n → Bool) → R)
    (W : Fin n → Fin n → R) : R :=
  Finset.univ.sum (fun x : Fin n → Bool =>
    Finset.univ.sum (fun y : Fin n → Bool => A y * B x *
      Finset.univ.prod (fun i => selector (y i)
        (Finset.univ.sum (fun j => W i j * (if x j then 1 else 0))))))

end Ssc.D1


