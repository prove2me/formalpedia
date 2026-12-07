-- Prove2me | Definitions.hex_88.hex_3d.Def_WeilConjectures_CurveTrace_PerfectGroupScalarActionFactors
-- name    : WeilConjectures_CurveTrace_PerfectGroupScalarActionFactors
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:07:57.445461+00:00
-- url     : https://prove2.me/theorems/883db5a1-46ae-5e80-9a36-dfd9c4a98e3f
-- title:
--   The action of a group element on the underlying abelian group of a module over a group algebra
-- statement:
--   Let $R$ be a commutative ring and $G$ a monoid.
--
--   - `GroupScalarChange.underlyingGroupAction`: for $g\in G$, the natural endomorphism of the functor sending an $R[G]$-module to its underlying abelian group, given by multiplication by $g$.
--   - `GroupScalarChange.moduleUnderlyingIso_action`: under the identification of the underlying group of an $R[G]$-module $N$ with that of its $R$-module, multiplication by $g$ corresponds to the action of $g$ on the $R$-module with $G$-action attached to $N$.
--   - `GroupScalarChange.actionModuleUnderlyingIso_action`: the same statement starting from an $R$-module with $G$-action and its associated $R[G]$-module.
--
--   **Formalization Note.** $R$ and $G$ are in `Type`, modules in universe $1$; $g$ acts through the basis element `MonoidAlgebra.single g 1`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.RepresentationTheory.Rep.Iso
import Definitions.hex_bc.hex_a2.Def_WeilConjectures_CurveTrace_PerfectGroupScalarChange
import Definitions.hex_2a.hex_14.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnderlying
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.GroupScalarChange

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] (G : Type) [Monoid G]

def _root_.WeilConjectures.CurveTrace.GroupScalarChange.underlyingGroupAction (g : G) :
    forget₂ (ModuleCat.{1} (MonoidAlgebra R G)) Ab.{1} ⟶
      forget₂ (ModuleCat.{1} (MonoidAlgebra R G)) Ab.{1} where
  app N := AddCommGrpCat.ofHom
    { toFun x := (MonoidAlgebra.single g 1 : MonoidAlgebra R G) • x
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  naturality N P f := by
    ext x
    exact (f.hom.map_smul (MonoidAlgebra.single g 1) x).symm

theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.moduleUnderlyingIso_action (N : ModuleCat.{1} (MonoidAlgebra R G)) (g : G) (x : N) :
    (WeilConjectures.CurveTrace.GroupScalarChange.moduleUnderlyingIso R G).hom.app N ((MonoidAlgebra.single g 1 : MonoidAlgebra R G) • x) =
      (((WeilConjectures.CurveTrace.GroupScalarChange.modulesToActions R G).functor.obj N).ρ g).hom ((WeilConjectures.CurveTrace.GroupScalarChange.moduleUnderlyingIso R G).hom.app N x) := by
  change (RestrictScalars.addEquiv R (MonoidAlgebra R G) N).symm
      ((MonoidAlgebra.single g 1 : MonoidAlgebra R G) • x) =
    Representation.ofModule N g ((RestrictScalars.addEquiv R (MonoidAlgebra R G) N).symm x)
  rw [← Representation.asAlgebraHom_single_one (Representation.ofModule N) g,
    Representation.ofModule_asAlgebraHom_apply_apply]
  simp only [AddEquiv.apply_symm_apply]

theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.actionModuleUnderlyingIso_action (A : Action (ModuleCat.{1} R) G) (g : G)
    (x : (WeilConjectures.CurveTrace.GroupScalarChange.modulesToActions R G).inverse.obj A) :
    (WeilConjectures.CurveTrace.GroupScalarChange.actionModuleUnderlyingIso R G).hom.app A
        ((MonoidAlgebra.single g 1 : MonoidAlgebra R G) • x) =
      (A.ρ g).hom ((WeilConjectures.CurveTrace.GroupScalarChange.actionModuleUnderlyingIso R G).hom.app A x) := by
  change ((Rep.ActionToRep R G).obj A).ρ.asModuleEquiv
      ((MonoidAlgebra.single g 1 : MonoidAlgebra R G) • x) =
    ((Rep.ActionToRep R G).obj A).ρ g (((Rep.ActionToRep R G).obj A).ρ.asModuleEquiv x)
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]

end WeilConjectures.CurveTrace.GroupScalarChange

end


