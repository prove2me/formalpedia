-- Prove2me | Definitions.hex_bf.hex_21.Def_WeilConjectures_CurveTrace_PerfectGroupHomBounds
-- name    : WeilConjectures_CurveTrace_PerfectGroupHomBounds
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:14:40.99144+00:00
-- url     : https://prove2.me/theorems/bf212127-7831-5387-bc7e-bf5db63a0ae5
-- title:
--   Linear maps into the group complex compute equivariant cohomology
-- statement:
--   For a proper smooth curve over an algebraically closed field, $G$ finite acting on a constructible sheaf $A$ killed by $n$ invertible with injective stalks, and a finite $\mathbb Z/n[G]$-module $P$: `groupHomCohomologyEquiv`: the cohomology of $\operatorname{Hom}_{\mathbb Z/n[G]}(P,-)$ applied to the group complex of $A$ is $H^q(X,\operatorname{Hom}_G(P,A))$.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a8.hex_70.Def_WeilConjectures_CurveTrace_PerfectFiniteHomDerived
import Definitions.hex_a3.hex_be.Def_WeilConjectures_CurveTrace_PerfectFrameCanonicalFibres
import Definitions.hex_6a.hex_58.Def_WeilConjectures_CurveTrace_PerfectGlobalModuleHomComparison

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Linear maps into the group complex compute equivariant cohomology -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  {G : Type} [Monoid G] [Finite G] (A : Action (SmallEtaleAbelianSheaf X) G)
  (n : ℕ) (hA : n • 𝟙 A.V = 0) [Finite (MonoidAlgebra (ZMod n) G)]
  (hi : ∀ x : X, Injective (TorsionActions.throughModule (sf (Godement.point X x)) n A.V hA A.ρ))
  (hconstruct : IsConstructibleTorsion A.V) (hn : (n : k) ≠ 0)
  (P : ModuleCat.{0} (MonoidAlgebra (ZMod n) G)) [Finite P]

/-- Cohomology of linear maps into the group complex as cohomology of the equivariant Hom sheaf. -/
def groupHomCohomologyEquiv (q : ℕ) :
    ((((moduleLinearHom P).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (Godement.Normalized.groupComplex X A.V n hA A.ρ)).homology (q : ℤ)) ≃+
        ((functor (moduleAction n G P)).obj A).H q :=
  ((HomologicalComplex.homologyFunctor Ab.{1} (ComplexShape.up ℤ) (q : ℤ)).mapIso
    (globalModuleHomIso A n hA P).symm).addCommGroupIsoToAddEquiv.trans
      (globalHomCohomologyEquiv (moduleAction n G P) A n hA hi q)

variable {L : SmallEtaleAbelianSheaf X} {M : Type} [AddCommGroup M] [Finite M]
  (R : FiniteFrameCover L M) [NeZero n]

end WeilConjectures.CurveTrace.FiniteHom


