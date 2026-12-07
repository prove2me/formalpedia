-- Prove2me | Definitions.hex_32.hex_a9.Def_WeilConjectures_CurveTrace_PerfectLiftComplexGroupAction
-- name    : WeilConjectures_CurveTrace_PerfectLiftComplexGroupAction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:18:28.21428+00:00
-- url     : https://prove2.me/theorems/32a9b7d6-67b8-58d2-ac38-370238ac393e
-- title:
--   The action of a monoid element on the underlying complex of abelian groups of a complex of modules over a group algebra
-- statement:
--   Let $R$ be a commutative ring and $G$ a monoid.
--
--   - `GroupScalarChange.complexGroupAction`: for a complex $K$ of $R[G]$-modules (of any shape) and $g\in G$, the endomorphism of the underlying complex of abelian groups given by multiplication by $g$.
--   - `TorsionActions.forgetLiftComplexIso_groupAction`: let $K$ be a complex of abelian groups whose terms are killed by $n$, with an action $\rho$ of $G$ by endomorphisms of complexes, and let $\tilde K$ be the corresponding complex of $(\mathbb Z/n)[G]$-modules. Under the identification of the underlying complex of $\tilde K$ with $K$, multiplication by $g$ corresponds to $\rho(g)$.
--
--   **Formalization Note.** $R$, $G$ are in `Type`, groups and modules in universe $1$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Iso
import Definitions.hex_57.hex_99.Def_WeilConjectures_CurveTrace_LiftActionComplex
import Definitions.hex_88.hex_3d.Def_WeilConjectures_CurveTrace_PerfectGroupScalarActionFactors
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules
set_option autoImplicit false

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace GroupScalarChange

def _root_.WeilConjectures.CurveTrace.GroupScalarChange.complexGroupAction {I : Type*} {c : ComplexShape I}
    (R : Type) [CommRing R] (G : Type) [Monoid G]
    (K : HomologicalComplex (ModuleCat.{1} (MonoidAlgebra R G)) c) (g : G) :
    End (((forget₂ (ModuleCat.{1} (MonoidAlgebra R G)) Ab.{1}).mapHomologicalComplex c).obj K) :=
  (NatTrans.mapHomologicalComplex (WeilConjectures.CurveTrace.GroupScalarChange.underlyingGroupAction R G g) c).app K

end GroupScalarChange

namespace TorsionActions

variable {I : Type*} {c : ComplexShape I} (n : ℕ)
  (K : HomologicalComplex Ab.{1} c) (hK : ∀ i, n • 𝟙 (K.X i) = 0)
  {G : Type} [Monoid G] (ρ : G →* End K)

theorem _root_.WeilConjectures.CurveTrace.TorsionActions.forgetLiftComplexIso_groupAction (g : G) :
    WeilConjectures.CurveTrace.GroupScalarChange.complexGroupAction (ZMod n) G (WeilConjectures.CurveTrace.TorsionActions.liftComplex n K hK ρ) g ≫
      (WeilConjectures.CurveTrace.TorsionActions.forgetLiftComplexIso n K hK ρ).hom =
    (WeilConjectures.CurveTrace.TorsionActions.forgetLiftComplexIso n K hK ρ).hom ≫ ρ g := by
  ext i x
  change (WeilConjectures.CurveTrace.TorsionActions.liftComplex n K hK ρ).X i at x
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n (K.X i) (hK i)
  change (WeilConjectures.CurveTrace.TorsionActions.representation n (K.X i) (hK i) (WeilConjectures.CurveTrace.TorsionActions.complexActionAt K ρ i)).asModuleEquiv
      ((MonoidAlgebra.single g 1 : MonoidAlgebra (ZMod n) G) • x) =
    (WeilConjectures.CurveTrace.TorsionActions.representation n (K.X i) (hK i) (WeilConjectures.CurveTrace.TorsionActions.complexActionAt K ρ i)) g
      ((WeilConjectures.CurveTrace.TorsionActions.representation n (K.X i) (hK i) (WeilConjectures.CurveTrace.TorsionActions.complexActionAt K ρ i)).asModuleEquiv x)
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]

end TorsionActions

end WeilConjectures.CurveTrace

end


