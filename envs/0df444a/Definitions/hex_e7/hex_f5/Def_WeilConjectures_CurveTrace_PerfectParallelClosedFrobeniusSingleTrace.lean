-- Prove2me | Definitions.hex_e7.hex_f5.Def_WeilConjectures_CurveTrace_PerfectParallelClosedFrobeniusSingleTrace
-- name    : WeilConjectures_CurveTrace_PerfectParallelClosedFrobeniusSingleTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:06:40.35248+00:00
-- url     : https://prove2.me/theorems/e7f5a045-67d9-5199-9e2a-09abef806c60
-- title:
--   The endomorphism of a module induced on degree-$0$ homology by an endomorphism of the complex concentrated in degree $0$
-- statement:
--   Let $R$ be a ring and $A$ a finite projective $R$-module. Write $A[0]$ for the cochain complex indexed by $\mathbb Z$ with $A$ in degree $0$.
--
--   The file contains one definition.
--
--   - `singleZeroHomologyAction`: for an endomorphism $\varphi$ of the complex $A[0]$, the endomorphism of $A$ obtained from the map induced by $\varphi$ on $H^0(A[0])$ through the canonical isomorphism $H^0(A[0])\cong A$. This definition does not require $A$ to be finite or projective.
--
--   The file contains no statement about traces or Frobenius.
--
--   **Formalization Note.** $R$ is in `Type` and $A$ in universe $1$; the finiteness and projectivity hypotheses are declared but not needed for the definition itself. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Module.Finite R A]` is not a hypothesis of `singleZeroHomologyAction`; `[Module.Projective R A]` is not a hypothesis of `singleZeroHomologyAction`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [Ring R] (A : ModuleCat.{1} R)
  [Module.Finite R A] [Module.Projective R A]

omit [Module.Finite R A] [Module.Projective R A] in
def _root_.WeilConjectures.CurveTrace.singleZeroHomologyAction (φ : End ((single (ModuleCat.{1} R) (ComplexShape.up ℤ) 0).obj A)) : End A :=
  (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 A).inv ≫ homologyMap φ 0 ≫
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 A).hom

end WeilConjectures.CurveTrace

end


