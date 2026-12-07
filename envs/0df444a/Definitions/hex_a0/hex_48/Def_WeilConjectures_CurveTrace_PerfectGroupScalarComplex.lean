-- Prove2me | Definitions.hex_a0.hex_48.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplex
-- name    : WeilConjectures_CurveTrace_PerfectGroupScalarComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:06:30.476595+00:00
-- url     : https://prove2.me/theorems/a0486fd1-963e-5d76-a23f-c83afa72567c
-- title:
--   Extension of scalars of complexes of modules over a group algebra, along a change of coefficient ring
-- statement:
--   Let $f\colon R\to S$ be a homomorphism of commutative rings and $G$ a monoid. Extension of scalars $N\mapsto S\otimes_RN$ with the induced $G$-action is a functor from $R[G]$-modules to $S[G]$-modules (`GroupScalarChange.extendScalars`, defined in another bundle).
--
--   - `extendScalars_additive`: this functor is additive. Registered as an instance.
--   - `complex`: for a cochain complex $K$ of $R[G]$-modules indexed by $\mathbb Z$, the complex of $S[G]$-modules obtained by applying the functor degreewise.
--   - `complexMap`: the induced map on a morphism of complexes.
--   - `homotopyEquiv`: the homotopy equivalence induced by a homotopy equivalence of complexes of $R[G]$-modules.
--   - `complex_projective`: if the term $K^i$ is a projective $R[G]$-module, the term of degree $i$ of the extended complex is a projective $S[G]$-module. Registered as an instance.
--
--   **Formalization Note.** $R$, $S$, $G$ are in `Type` and modules in universe $1$.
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

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace.GroupScalarChange

variable (R S : Type) [CommRing R] [CommRing S] (G : Type) [Monoid G] (f : R →+* S)

instance _root_.WeilConjectures.CurveTrace.GroupScalarChange.extendScalars_additive : (WeilConjectures.CurveTrace.GroupScalarChange.extendScalars R S G f).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (by
    simp only [rightExactFunctor_iff]
    infer_instance)

def _root_.WeilConjectures.CurveTrace.GroupScalarChange.complex (K : CochainComplex (ModuleCat.{1} (MonoidAlgebra R G)) ℤ) :
    CochainComplex (ModuleCat.{1} (MonoidAlgebra S G)) ℤ :=
  ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars R S G f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

def _root_.WeilConjectures.CurveTrace.GroupScalarChange.complexMap {K L : CochainComplex (ModuleCat.{1} (MonoidAlgebra R G)) ℤ} (a : K ⟶ L) :
    WeilConjectures.CurveTrace.GroupScalarChange.complex R S G f K ⟶ WeilConjectures.CurveTrace.GroupScalarChange.complex R S G f L :=
  ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars R S G f).mapHomologicalComplex (ComplexShape.up ℤ)).map a

def _root_.WeilConjectures.CurveTrace.GroupScalarChange.homotopyEquiv {K L : CochainComplex (ModuleCat.{1} (MonoidAlgebra R G)) ℤ}
    (e : HomotopyEquiv K L) : HomotopyEquiv (WeilConjectures.CurveTrace.GroupScalarChange.complex R S G f K) (WeilConjectures.CurveTrace.GroupScalarChange.complex R S G f L) :=
  (WeilConjectures.CurveTrace.GroupScalarChange.extendScalars R S G f).mapHomotopyEquiv e

instance _root_.WeilConjectures.CurveTrace.GroupScalarChange.complex_projective (K : CochainComplex (ModuleCat.{1} (MonoidAlgebra R G)) ℤ)
    (i : ℤ) [Module.Projective (MonoidAlgebra R G) (K.X i)] :
    Module.Projective (MonoidAlgebra S G) ((WeilConjectures.CurveTrace.GroupScalarChange.complex R S G f K).X i) := by
  change Module.Projective (MonoidAlgebra S G) ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars R S G f).obj (K.X i))
  infer_instance

end WeilConjectures.CurveTrace.GroupScalarChange

end


