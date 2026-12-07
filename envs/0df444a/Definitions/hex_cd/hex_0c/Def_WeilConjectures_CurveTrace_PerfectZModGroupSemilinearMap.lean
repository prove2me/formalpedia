-- Prove2me | Definitions.hex_cd.hex_0c.Def_WeilConjectures_CurveTrace_PerfectZModGroupSemilinearMap
-- name    : WeilConjectures_CurveTrace_PerfectZModGroupSemilinearMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T10:50:57.283999+00:00
-- url     : https://prove2.me/theorems/cd0cfe6d-89d8-526a-a1ff-71eb81594d65
-- title:
--   For $m\mid n$, an additive map from a $(\mathbb Z/n)[G]$-module to a $(\mathbb Z/m)[G]$-module commuting with the elements of $G$, as a map semilinear over the reduction of group algebras
-- statement:
--   Let $m$ divide $n$ and $G$ be a monoid, and let $\varrho\colon(\mathbb Z/n)[G]\to(\mathbb Z/m)[G]$ be the ring homomorphism induced by the reduction $\mathbb Z/n\to\mathbb Z/m$.
--
--   - `zmodGroupSemilinearMap`: let $P$ be a $(\mathbb Z/n)[G]$-module, $Q$ a $(\mathbb Z/m)[G]$-module and $u\colon P\to Q$ an additive map with $u(g\cdot x)=g\cdot u(x)$ for all $g\in G$ and $x\in P$. This is $u$ as a $\varrho$-semilinear map.
--   - `GroupScalarChange.groupScalarUnitSemilinear`: for a $(\mathbb Z/n)[G]$-module $N$, the $\varrho$-semilinear map from $N$ to its extension of scalars to $(\mathbb Z/m)[G]$ given by the component of `groupScalarUnitNat h G` at $N$.
--
--   **Formalization Note.** $G$ is in `Type`; $P$ and $Q$ are universe polymorphic and $N$ is in universe $1$; $G$ is only a monoid. In the hypothesis on $u$, $g$ denotes the basis elements `MonoidAlgebra.single g 1` of the two group algebras.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_bc.hex_a2.Def_WeilConjectures_CurveTrace_PerfectGroupScalarChange
import Definitions.hex_8f.hex_fa.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitAction
import Definitions.hex_02.hex_2f.Def_WeilConjectures_CurveTrace_PerfectGroupScalarUnitNaturality
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {m n : ℕ} (h : m ∣ n) {G : Type} [Monoid G]
  {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
  [Module (MonoidAlgebra (ZMod n) G) P] [Module (MonoidAlgebra (ZMod m) G) Q]

def _root_.WeilConjectures.CurveTrace.zmodGroupSemilinearMap (u : P →+ Q)
    (hu : ∀ g x, u ((MonoidAlgebra.single g 1 : MonoidAlgebra (ZMod n) G) • x) =
      (MonoidAlgebra.single g 1 : MonoidAlgebra (ZMod m) G) • u x) :
    P →ₛₗ[MonoidAlgebra.mapRingHom G (ZMod.castHom h (ZMod m))] Q :=
  { u with
    map_smul' := by
      intro a x
      change u (a • x) = (MonoidAlgebra.mapRingHom G (ZMod.castHom h (ZMod m))) a • u x
      induction a using MonoidAlgebra.induction_on with
      | of g =>
        change u ((MonoidAlgebra.single g 1 : MonoidAlgebra (ZMod n) G) • x) =
          (MonoidAlgebra.mapRingHom G (ZMod.castHom h (ZMod m))) (MonoidAlgebra.single g 1) • u x
        rw [MonoidAlgebra.mapRingHom_single, map_one]
        exact hu g x
      | add a b ha hb => simp only [add_smul, map_add, ha, hb]
      | smul r a ha =>
        obtain ⟨z, rfl⟩ := ZMod.intCast_surjective r
        rw [Int.cast_smul_eq_zsmul, smul_assoc, map_zsmul, ha, map_zsmul, smul_assoc] }

namespace GroupScalarChange

variable (G) (N : ModuleCat.{1} (MonoidAlgebra (ZMod n) G))

def _root_.WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitSemilinear :
    N →ₛₗ[MonoidAlgebra.mapRingHom G (ZMod.castHom h (ZMod m))]
      (WeilConjectures.CurveTrace.GroupScalarChange.extendScalars (ZMod n) (ZMod m) G (ZMod.castHom h (ZMod m))).obj N :=
  WeilConjectures.CurveTrace.zmodGroupSemilinearMap h ((WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat h G).app N).hom
    (WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitNat_action h G N)

end GroupScalarChange

end WeilConjectures.CurveTrace

end


