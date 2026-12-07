-- Prove2me | Definitions.hex_2a.hex_14.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnderlying
-- name    : WeilConjectures_CurveTrace_PerfectGroupScalarUnderlying
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:06:29.569455+00:00
-- url     : https://prove2.me/theorems/2a147348-124e-52fa-9116-891a7b5b3f16
-- title:
--   Underlying abelian groups of modules over a group algebra and of their extension of scalars
-- statement:
--   Let $R$ be a commutative ring and $G$ a monoid. Modules over the group algebra $R[G]$ are equivalent to $R$-modules with a $G$-action (`GroupScalarChange.modulesToActions`).
--
--   - `coefficientModuleFunctor`: the functor from $R[G]$-modules to $R$-modules forgetting the action of $G$.
--   - `coefficientModuleFunctor_additive`: it is additive. Registered as an instance.
--   - `moduleUnderlyingIso`: a natural isomorphism between the underlying abelian group of an $R[G]$-module and the underlying abelian group of its $R$-module.
--   - `actionModuleUnderlyingIso`: a natural isomorphism between the underlying abelian group of the $R[G]$-module attached to an $R$-module with $G$-action and the underlying abelian group of that $R$-module.
--   - `extendUnderlyingIso`: for a ring homomorphism $f\colon R\to S$, a natural isomorphism between the underlying abelian group of the extension of scalars of an $R[G]$-module to $S[G]$ and the underlying abelian group of $S\otimes_R(\text{its }R\text{-module})$.
--
--   **Formalization Note.** $R$, $S$, $G$ are in `Type` and modules in universe $1$. The isomorphisms are identities on elements, up to the type synonyms `RestrictScalars` and `Representation.asModule`.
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
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace.GroupScalarChange

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] (G : Type) [Monoid G]

def _root_.WeilConjectures.CurveTrace.GroupScalarChange.coefficientModuleFunctor : ModuleCat.{1} (MonoidAlgebra R G) ⥤ ModuleCat.{1} R :=
  (WeilConjectures.CurveTrace.GroupScalarChange.modulesToActions R G).functor ⋙ Action.forget (ModuleCat.{1} R) G

instance _root_.WeilConjectures.CurveTrace.GroupScalarChange.coefficientModuleFunctor_additive : (WeilConjectures.CurveTrace.GroupScalarChange.coefficientModuleFunctor R G).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (by
    simp only [rightExactFunctor_iff]
    exact comp_preservesFiniteColimits _ _)

def _root_.WeilConjectures.CurveTrace.GroupScalarChange.moduleUnderlyingIso : forget₂ (ModuleCat.{1} (MonoidAlgebra R G)) Ab.{1} ≅
    WeilConjectures.CurveTrace.GroupScalarChange.coefficientModuleFunctor R G ⋙ forget₂ (ModuleCat.{1} R) Ab.{1} :=
  NatIso.ofComponents
    (fun N => (RestrictScalars.addEquiv R (MonoidAlgebra R G) N).symm.toAddCommGrpIso)
    (by intro N P f; ext x; rfl)

def _root_.WeilConjectures.CurveTrace.GroupScalarChange.actionModuleUnderlyingIso :
    (WeilConjectures.CurveTrace.GroupScalarChange.modulesToActions R G).inverse ⋙ forget₂ (ModuleCat.{1} (MonoidAlgebra R G)) Ab.{1} ≅
      Action.forget (ModuleCat.{1} R) G ⋙ forget₂ (ModuleCat.{1} R) Ab.{1} :=
  NatIso.ofComponents
    (fun A => ((Rep.ActionToRep R G).obj A).ρ.asModuleEquiv.toAddEquiv.toAddCommGrpIso)
    (by intro A B f; ext x; rfl)

variable (S : Type) [CommRing S] (f : R →+* S)

def _root_.WeilConjectures.CurveTrace.GroupScalarChange.extendUnderlyingIso :
    WeilConjectures.CurveTrace.GroupScalarChange.extendScalars R S G f ⋙ forget₂ (ModuleCat.{1} (MonoidAlgebra S G)) Ab.{1} ≅
      WeilConjectures.CurveTrace.GroupScalarChange.coefficientModuleFunctor R G ⋙ ModuleCat.extendScalars f ⋙ forget₂ (ModuleCat.{1} S) Ab.{1} :=
  Functor.isoWhiskerLeft
    ((WeilConjectures.CurveTrace.GroupScalarChange.modulesToActions R G).functor ⋙ (ModuleCat.extendScalars f).mapAction G)
    (WeilConjectures.CurveTrace.GroupScalarChange.actionModuleUnderlyingIso S G)

end WeilConjectures.CurveTrace.GroupScalarChange

end


