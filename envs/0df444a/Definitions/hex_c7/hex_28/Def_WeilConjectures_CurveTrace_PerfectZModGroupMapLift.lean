-- Prove2me | Definitions.hex_c7.hex_28.Def_WeilConjectures_CurveTrace_PerfectZModGroupMapLift
-- name    : WeilConjectures_CurveTrace_PerfectZModGroupMapLift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:55:31.753886+00:00
-- url     : https://prove2.me/theorems/c728a839-42b3-5722-989d-e1429d052ace
-- title:
--   An additive map commuting with the elements of a monoid is linear over the group algebra with coefficients $\mathbb Z/m$
-- statement:
--   Let $m$ be a natural number, $G$ a monoid, $N$ and $P$ modules over the group algebra $(\mathbb Z/m)[G]$, and $f\colon N\to P$ an additive map with $f(g\cdot x)=g\cdot f(x)$ for all $g\in G$ and $x\in N$.
--
--   - `zmodGroupMap_smul`: $f(a\cdot x)=a\cdot f(x)$ for all $a\in(\mathbb Z/m)[G]$.
--   - `zmodGroupMapLift`: $f$ as a morphism of $(\mathbb Z/m)[G]$-modules.
--
--   **Formalization Note.** $G$ is in `Type` and the modules in universe $1$; $g\cdot x$ is multiplication by the basis element `MonoidAlgebra.single g 1`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.QuotSMulTop
set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (m : ℕ) (G : Type) [Monoid G]
  {N P : ModuleCat.{1} (MonoidAlgebra (ZMod m) G)}
  (f : N →+ P)
  (hf : ∀ (g : G) (x : N),
    f ((MonoidAlgebra.single g 1 : MonoidAlgebra (ZMod m) G) • x) =
      (MonoidAlgebra.single g 1 : MonoidAlgebra (ZMod m) G) • f x)

include hf in
theorem _root_.WeilConjectures.CurveTrace.zmodGroupMap_smul (a : MonoidAlgebra (ZMod m) G) (x : N) :
    f (a • x) = a • f x := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [add_smul, map_add, ha, hb]
  | single g r =>
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective r
      have hz : (MonoidAlgebra.single g (z : ZMod m) : MonoidAlgebra (ZMod m) G) =
          z • (MonoidAlgebra.single g 1 : MonoidAlgebra (ZMod m) G) := by
        simp only [MonoidAlgebra.smul_single, zsmul_eq_mul, mul_one]
      rw [hz, smul_assoc, map_zsmul, hf, smul_assoc]

def _root_.WeilConjectures.CurveTrace.zmodGroupMapLift : N ⟶ P :=
  ModuleCat.ofHom
    { f with map_smul' := WeilConjectures.CurveTrace.zmodGroupMap_smul m G f hf }

end WeilConjectures.CurveTrace

end


