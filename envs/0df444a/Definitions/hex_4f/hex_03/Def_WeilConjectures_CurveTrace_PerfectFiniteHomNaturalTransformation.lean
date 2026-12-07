-- Prove2me | Definitions.hex_4f.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteHomNaturalTransformation
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomNaturalTransformation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:37.427289+00:00
-- url     : https://prove2.me/theorems/4f03b568-b8fa-5c99-b9fd-4a946f771c14
-- title:
--   A natural transformation of functors induces a morphism between the images of an object with group action
-- statement:
--   Let $\mathcal C$, $\mathcal D$ be abelian categories, $F,H\colon\mathcal C\to\mathcal D$ additive functors preserving finite limits, and $\alpha\colon F\to H$ a natural transformation. Let $G$ be a finite monoid and $A$ an object of $\mathcal C$ with an action of $G$, with underlying object $V$.
--
--   The file contains one definition.
--
--   - `FiniteHom.actionTransformation`: the morphism $F(A)\to H(A)$ of objects of $\mathcal D$ with $G$-action whose underlying morphism is $\alpha_V$; it is equivariant by naturality of $\alpha$.
--
--   **Formalization Note.** An additive action $\sigma$ of $G$ on a finite abelian group $M$ is declared as a variable, but the definition does not use it. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Abelian C]` is not a hypothesis of `actionTransformation`; `[Abelian D]` is not a hypothesis of `actionTransformation`; `[Finite G]` is not a hypothesis of `actionTransformation`; `[PreservesFiniteLimits F]` is not a hypothesis of `actionTransformation`; `[PreservesFiniteLimits H]` is not a hypothesis of `actionTransformation`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M)
  {F H : C ⥤ D} [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits H] (α : F ⟶ H)

def _root_.WeilConjectures.CurveTrace.FiniteHom.actionTransformation (A : Action C G) : (F.mapAction G).obj A ⟶ (H.mapAction G).obj A where
  hom := α.app A.V
  comm g := α.naturality (A.ρ g)

end WeilConjectures.CurveTrace.FiniteHom

end


