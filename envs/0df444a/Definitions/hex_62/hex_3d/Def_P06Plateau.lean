-- Prove2me | Definitions.hex_62.hex_3d.Def_P06Plateau
-- name    : P06Plateau
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:29:06.099242+00:00
-- url     : https://prove2.me/theorems/623d5ee2-9e36-5b26-a4b8-962771fc3266
-- title:
--   Polynomial coefficient truncations of rational-function columns
-- statement:
--   Given finitely many columns over $K(X)$, let $U_0=0$ and $U_{t+1}=\operatorname{span}_K\{a_i\}+XU_t$. These are the images with coefficient polynomials of degree strictly below the index. Write $D(t)=\dim_K U_t$, $\delta(t)=D(t+1)-D(t)$, and $r$ for the dimension of the column span over the full fraction field.
-- source:
--   P06-10, early stability of truncated ranks, 12 December 2026, 10:57 UTC. The proof here replaces the supplied kernel basis by a shift-space argument.

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith

namespace P06Plateau
open Module Submodule
variable {K ι κ : Type} [Field K]

/-- Multiplication by the indeterminate, viewed as a linear operator over constants. -/
noncomputable def shift (K κ : Type) [Field K] :
    (κ → RatFunc K) →ₗ[K] (κ → RatFunc K) :=
  Algebra.lsmul K K (κ → RatFunc K) (RatFunc.X : RatFunc K)

/-- Horner generation of all linear combinations of the given columns with
    coefficient polynomials of degree strictly less than the argument. -/
noncomputable def cut (a : ι → κ → RatFunc K) : ℕ → Submodule K (κ → RatFunc K)
  | 0 => ⊥
  | t+1 => span K (Set.range a) ⊔ (cut a t).map (shift K κ)

noncomputable def dimAt (a : ι → κ → RatFunc K) (t : ℕ) := finrank K (cut a t)
noncomputable def jump (a : ι → κ → RatFunc K) (t : ℕ) := dimAt a (t+1) - dimAt a t
noncomputable def fieldRank (a : ι → κ → RatFunc K) :=
  finrank (RatFunc K) (span (RatFunc K) (Set.range a))
end P06Plateau


