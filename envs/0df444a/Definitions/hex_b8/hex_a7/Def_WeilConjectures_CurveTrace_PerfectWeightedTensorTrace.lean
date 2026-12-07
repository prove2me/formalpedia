-- Prove2me | Definitions.hex_b8.hex_a7.Def_WeilConjectures_CurveTrace_PerfectWeightedTensorTrace
-- name    : WeilConjectures_CurveTrace_PerfectWeightedTensorTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:55:19.771014+00:00
-- url     : https://prove2.me/theorems/b8a736fd-7ef2-5da4-90fd-c1ba15a89571
-- title:
--   The endomorphism $f\otimes t$ of a balanced tensor product
-- statement:
--   Let $k$ be a commutative ring, $A$ a $k$-algebra, $M$ a right $A$-module (a module over $A^{\mathrm{op}}$) and $N$ a left $A$-module, compatibly with $k$.
--
--   The file contains one definition.
--
--   - `Balanced.weightedTensorEnd`: for an $A^{\mathrm{op}}$-linear endomorphism $f$ of $M$ and an $A$-linear endomorphism $t$ of $N$, the $k$-linear endomorphism $f\otimes t$ of the balanced tensor product $M\otimes_AN$.
--
--   The file contains no trace formula.
--
--   **Formalization Note.** $N$ is declared finite projective over $k$, but the definition does not use this. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Module.Finite k N]` is not a hypothesis of `weightedTensorEnd`; `[Module.Projective k N]` is not a hypothesis of `weightedTensorEnd`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b6.hex_d6.Def_WeilConjectures_CurveTrace_PerfectBalanced
set_option autoImplicit false

noncomputable section

namespace WeilConjectures.CurveTrace.Balanced

variable (k A N : Type*) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [Module.Finite k N] [Module.Projective k N]
  {M : Type*} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k Aᵐᵒᵖ M]

def _root_.WeilConjectures.CurveTrace.Balanced.weightedTensorEnd (f : M →ₗ[Aᵐᵒᵖ] M) (t : N →ₗ[A] N) :
    WeilConjectures.CurveTrace.Balanced.Tensor k A M N →ₗ[k] WeilConjectures.CurveTrace.Balanced.Tensor k A M N :=
  WeilConjectures.CurveTrace.Balanced.map (f.restrictScalars k) (t.restrictScalars k)
    (fun a m => f.map_smul (MulOpposite.op a) m) (fun a n => t.map_smul a n)

end WeilConjectures.CurveTrace.Balanced

end


