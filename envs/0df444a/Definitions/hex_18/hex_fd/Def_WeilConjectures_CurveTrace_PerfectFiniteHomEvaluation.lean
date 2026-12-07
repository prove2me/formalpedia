-- Prove2me | Definitions.hex_18.hex_fd.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEvaluation
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomEvaluation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:37.578619+00:00
-- url     : https://prove2.me/theorems/18fd5590-95bd-53d4-9102-bc0592780541
-- title:
--   Evaluation at an element, from the object of equivariant homomorphisms to the underlying object
-- statement:
--   Let $\mathcal C$ be an abelian category, $G$ a finite monoid acting additively on a finite abelian group $M$ through $\sigma\colon G\to\operatorname{End}(M)$, and $A$ an object of $\mathcal C$ with an action of $G$, with underlying object $V$. The object $\mathcal Hom_G(M,A)$ of additive $G$-equivariant maps $M\to A$ is defined in this project as the kernel of a map $V^M\to V^{\mathrm{Rel}}$ expressing additivity and equivariance (`FiniteHom.functor σ`).
--
--   The file contains one definition.
--
--   - `FiniteHom.evaluation`: for $i\in M$, the morphism $\mathcal Hom_G(M,A)\to V$ obtained by composing the inclusion of the kernel into $V^M$ with the projection onto the factor of index $i$.
--
--   **Formalization Note.** $G$ and $M$ are in `Type`. A second abelian category $\mathcal D$ is declared as a variable but not used by the definition.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M)

def _root_.WeilConjectures.CurveTrace.FiniteHom.evaluation (A : Action C G) (i : M) : (WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A ⟶ A.V :=
  kernel.ι (WeilConjectures.CurveTrace.FiniteHom.relationMap σ A) ≫ Pi.π (fun _ : M => A.V) i

end WeilConjectures.CurveTrace.FiniteHom

end


