-- Prove2me | Definitions.hex_89.hex_31.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalarsComplement
-- name    : WeilConjectures_CurveTrace_PerfectTrivialGroupScalarsComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:55:31.074113+00:00
-- url     : https://prove2.me/theorems/8931bc89-417a-57b7-a356-78a99474e229
-- title:
--   A finite projective $\mathbb Z/n$-module is injective, as a module over the group algebra of the trivial monoid
-- statement:
--   Let $n\neq0$ be a natural number and $B$ a finite abelian group killed by $n$, so that $B$ is a $\mathbb Z/n$-module. Let $\rho$ be an action on $B$ of the monoid with one element. The pair $(B,\rho)$ defines a module over the group algebra $(\mathbb Z/n)[\{1\}]$ (`TorsionActions.moduleObject`), a ring isomorphic to $\mathbb Z/n$.
--
--   The file proves one statement.
--
--   - `TrivialGroupScalars.coefficient_injective`: if $B$ is a projective $\mathbb Z/n$-module, then this module is an injective object of the category of $(\mathbb Z/n)[\{1\}]$-modules.
--
--   **Formalization Note.** $B$ is an abelian group in universe $1$ and the monoid is `PUnit`. The $\mathbb Z/n$-module structure on $B$ is the one induced by the hypothesis $n\cdot\mathrm{id}_B=0$.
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
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_66.hex_aa.Def_WeilConjectures_CurveTrace_PerfectFiniteGroupModules
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.TrivialGroupScalars.trivialScalarsBackwardInvPair
attribute [local instance] WeilConjectures.CurveTrace.TrivialGroupScalars.trivialScalarsForwardInvPair

noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace WeilConjectures.CurveTrace.TrivialGroupScalars

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ)

variable (B : Ab.{1}) (hB : n • 𝟙 B = 0) (ρ : PUnit →* End B)

variable [NeZero n] [Finite B]

theorem _root_.WeilConjectures.CurveTrace.TrivialGroupScalars.coefficient_injective
    (hp : letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B hB; Module.Projective (ZMod n) B) :
    Injective (WeilConjectures.CurveTrace.TorsionActions.moduleObject n B hB ρ) := by
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B hB
  letI := hp
  letI : Module.Projective (WeilConjectures.CurveTrace.TrivialGroupScalars.A n) (WeilConjectures.CurveTrace.TorsionActions.moduleObject n B hB ρ) :=
    Module.Projective.of_equiv (WeilConjectures.CurveTrace.TrivialGroupScalars.coefficientSemilinearEquiv n B hB ρ)
  letI : Finite (WeilConjectures.CurveTrace.TorsionActions.moduleObject n B hB ρ) :=
    Finite.of_equiv B (WeilConjectures.CurveTrace.TrivialGroupScalars.coefficientSemilinearEquiv n B hB ρ).toEquiv
  letI : Module.Injective (WeilConjectures.CurveTrace.TrivialGroupScalars.A n) (WeilConjectures.CurveTrace.TorsionActions.moduleObject n B hB ρ) :=
    WeilConjectures.CurveTrace.GroupAlgebra.finite_injective_of_projective_large n PUnit _
  convert (Module.injective_object_of_injective_module (WeilConjectures.CurveTrace.TrivialGroupScalars.A n)
    (WeilConjectures.CurveTrace.TorsionActions.moduleObject n B hB ρ)) using 1 <;> rfl

end WeilConjectures.CurveTrace.TrivialGroupScalars

end


