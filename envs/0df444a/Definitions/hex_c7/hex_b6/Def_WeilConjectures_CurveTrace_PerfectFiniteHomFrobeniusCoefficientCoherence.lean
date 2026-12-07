-- Prove2me | Definitions.hex_c7.hex_b6.Def_WeilConjectures_CurveTrace_PerfectFiniteHomFrobeniusCoefficientCoherence
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomFrobeniusCoefficientCoherence
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:07:35.604083+00:00
-- url     : https://prove2.me/theorems/c7b6711b-04ee-572e-b741-0ad7510a31a4
-- title:
--   The equivariant morphism induced by a natural transformation $F\,;T\to F$ on the image of an object with group action
-- statement:
--   Let $\mathcal C$, $\mathcal D$ be abelian categories, $F\colon\mathcal C\to\mathcal D$ and $T\colon\mathcal D\to\mathcal D$ additive functors preserving finite limits, $\alpha\colon F\,;T\to F$ a natural transformation ($F\,;T$ is $F$ followed by $T$), $G$ a finite monoid and $A$ an object of $\mathcal C$ with $G$-action.
--
--   The file contains one definition.
--
--   - `FiniteHom.actionDescentTransformation`: the morphism $T(F(A))\to F(A)$ of objects of $\mathcal D$ with $G$-action whose underlying morphism is $\alpha$ at the underlying object of $A$.
--
--   The file contains no coherence statement.
--
--   **Formalization Note.** An additive action $\sigma$ of $G$ on a finite abelian group is declared but not used. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Abelian C]` is not a hypothesis of `actionDescentTransformation`; `[Abelian D]` is not a hypothesis of `actionDescentTransformation`; `[Finite G]` is not a hypothesis of `actionDescentTransformation`; `[PreservesFiniteLimits F]` is not a hypothesis of `actionDescentTransformation`; `[PreservesFiniteLimits T]` is not a hypothesis of `actionDescentTransformation`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Definitions.hex_4f.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteHomNaturalTransformation
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] comp_preservesFiniteLimits

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M) (F : C ⥤ D) (T : D ⥤ D)
  [F.Additive] [T.Additive] [PreservesFiniteLimits F] [PreservesFiniteLimits T]
  (α : F ⋙ T ⟶ F) (A : Action C G)

def _root_.WeilConjectures.CurveTrace.FiniteHom.actionDescentTransformation :
    (T.mapAction G).obj ((F.mapAction G).obj A) ⟶ (F.mapAction G).obj A :=
  (Functor.mapActionComp G F T).inv.app A ≫ WeilConjectures.CurveTrace.FiniteHom.actionTransformation α A

end WeilConjectures.CurveTrace.FiniteHom

end


