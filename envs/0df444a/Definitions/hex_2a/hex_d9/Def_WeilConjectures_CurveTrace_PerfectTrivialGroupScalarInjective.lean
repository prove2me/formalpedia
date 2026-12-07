-- Prove2me | Definitions.hex_2a.hex_d9.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalarInjective
-- name    : WeilConjectures_CurveTrace_PerfectTrivialGroupScalarInjective
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:10.613945+00:00
-- url     : https://prove2.me/theorems/2ad9a9af-c9ca-5a0f-ba68-1e67a5bc2d6c
-- title:
--   A finite projective $\mathbb Z/n$-module is an injective $\mathbb Z/n$-module
-- statement:
--   Let $n$ be a natural number. The group algebra of the one-element monoid over $\mathbb Z/n$ is isomorphic to $\mathbb Z/n$, and restriction of scalars along this isomorphism is the functor `scalarFunctor n` from its modules to $\mathbb Z/n$-modules.
--
--   - `TrivialGroupScalars.scalarFunctor_isEquivalence`: this functor is an equivalence of categories. Registered as an instance.
--   - `TrivialGroupScalars.coefficientModule_injective`: for $n\neq0$ and a finite abelian group $B$ killed by $n$, if $B$ is a projective $\mathbb Z/n$-module then $B$ is an injective $\mathbb Z/n$-module (`Module.Injective`).
--
--   **Formalization Note.** $B$ is an abelian group in universe $1$ with the $\mathbb Z/n$-module structure induced by $n\cdot\mathrm{id}_B=0$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
import Definitions.hex_89.hex_31.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalarsComplement
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.TrivialGroupScalars.trivialScalarsBackwardInvPair
attribute [local instance] WeilConjectures.CurveTrace.TrivialGroupScalars.trivialScalarsForwardInvPair

noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace WeilConjectures.CurveTrace.TrivialGroupScalars

variable (n : ℕ)

instance _root_.WeilConjectures.CurveTrace.TrivialGroupScalars.scalarFunctor_isEquivalence : (WeilConjectures.CurveTrace.TrivialGroupScalars.scalarFunctor.{0} n).IsEquivalence := by
  unfold WeilConjectures.CurveTrace.TrivialGroupScalars.scalarFunctor
  infer_instance

variable [NeZero n] (B : Ab.{1}) (hB : n • 𝟙 B = 0) [Finite B]

theorem _root_.WeilConjectures.CurveTrace.TrivialGroupScalars.coefficientModule_injective
    (hp : letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B hB; Module.Projective (ZMod n) B) :
    letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B hB; Module.Injective (ZMod n) B := by
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B hB
  have : Injective (WeilConjectures.CurveTrace.TorsionActions.moduleObject n B hB (1 : PUnit →* End B)) :=
    WeilConjectures.CurveTrace.TrivialGroupScalars.coefficient_injective n B hB 1 hp
  have : Module.Injective (WeilConjectures.CurveTrace.TrivialGroupScalars.A.{0} n) (WeilConjectures.CurveTrace.TorsionActions.moduleObject n B hB (1 : PUnit →* End B)) :=
    Module.injective_module_of_injective_object _ _
  exact Module.Injective.of_ringEquiv (WeilConjectures.CurveTrace.TrivialGroupScalars.ringEquiv.{0} n)
    (WeilConjectures.CurveTrace.TrivialGroupScalars.coefficientSemilinearEquiv n B hB (1 : PUnit →* End B)).symm

end WeilConjectures.CurveTrace.TrivialGroupScalars

end


