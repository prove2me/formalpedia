-- Prove2me | Definitions.hex_f4.hex_69.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartShriek
-- name    : WeilConjectures_CurveTrace_PerfectParallelResolutionChartShriek
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:07:32.168854+00:00
-- url     : https://prove2.me/theorems/f469ea69-22bf-560d-86d2-9e3d425be296
-- title:
--   The free sheaf modulo $n$ on an étale object is the extension by zero of the constant sheaf $\mathbb Z/n$, and is constructible
-- statement:
--   Let $X$ be a scheme, $U$ an étale $X$-scheme and $n$ a natural number. The *generator* of $U$ modulo $n$ (`ResolutionChart.generator U n`) is the cokernel of multiplication by $n$ on the free abelian sheaf on $U$, an abelian sheaf on the small étale site of $X$; it carries a tautological section over $U$ (`canonicalSection`), and maps from it to a sheaf $F$ killed by $n$ correspond to sections of $F$ over $U$ (`ofSection`). Write $j\colon U\to X$ for the structure morphism and $j_!(\mathbb Z/n)$ for the extension by zero of the constant sheaf $\mathbb Z/n$ on $U$, with its universal section over $U$.
--
--   - `toShriek`: the map from the generator of $U$ modulo $n$ to $j_!(\mathbb Z/n)$ attached to the universal section.
--   - `fromShriek`: the map from $j_!(\mathbb Z/n)$ to the generator attached to the tautological section.
--   - `toShriek_section`, `fromShriek_section`: these maps exchange the tautological section and the universal section.
--   - `shriekIso`: the resulting isomorphism between the generator of $U$ modulo $n$ and $j_!(\mathbb Z/n)$.
--   - `constructible`: if $X$ is locally Noetherian, $U$ is affine and $n\neq0$, the generator is a constructible torsion sheaf (`IsConstructibleTorsion`).
--
--   **Formalization Note.** Schemes are in universe $0$; $\mathbb Z/n$ is the abelian group `zmodAb n`, a universe lift of `ZMod n`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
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
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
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
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_bb.hex_52.Def_WeilConjectures_CurveTrace_PerfectResolutionChartBasic
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_9d.hex_04.Def_WeilConjectures_Etale_GeneratorSheavesHeavy
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ResolutionChart

variable {X : Scheme.{0}} (U : X.Etale) (n : ℕ)


def _root_.WeilConjectures.CurveTrace.ResolutionChart.toShriek : WeilConjectures.CurveTrace.ResolutionChart.generator U n ⟶ WeilConjectures.Etale.TorsionColim.genSheaf U n :=
  WeilConjectures.CurveTrace.ResolutionChart.ofSection U n WeilConjectures.Etale.TorsionColim.nsmul_id_genSheaf (WeilConjectures.Etale.TorsionColim.eSec U n)


def _root_.WeilConjectures.CurveTrace.ResolutionChart.fromShriek : WeilConjectures.Etale.TorsionColim.genSheaf U n ⟶ WeilConjectures.CurveTrace.ResolutionChart.generator U n :=
  WeilConjectures.Etale.TorsionColim.gen (WeilConjectures.CurveTrace.ResolutionChart.canonicalSection U n) (WeilConjectures.CurveTrace.ResolutionChart.section_killed U n)

@[simp] theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.toShriek_section :
    (WeilConjectures.CurveTrace.ResolutionChart.toShriek U n).hom.app (op U) (WeilConjectures.CurveTrace.ResolutionChart.canonicalSection U n) = WeilConjectures.Etale.TorsionColim.eSec U n :=
  WeilConjectures.CurveTrace.ResolutionChart.ofSection_apply U n _ _

@[simp] theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.fromShriek_section :
    (WeilConjectures.CurveTrace.ResolutionChart.fromShriek U n).hom.app (op U) (WeilConjectures.Etale.TorsionColim.eSec U n) = WeilConjectures.CurveTrace.ResolutionChart.canonicalSection U n :=
  WeilConjectures.Etale.TorsionColim.gen_app_eSec _ _


def _root_.WeilConjectures.CurveTrace.ResolutionChart.shriekIso : WeilConjectures.CurveTrace.ResolutionChart.generator U n ≅ (WeilConjectures.Etale.shriek U.hom).obj (WeilConjectures.Etale.const U.left (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)) where
  hom := WeilConjectures.CurveTrace.ResolutionChart.toShriek U n
  inv := WeilConjectures.CurveTrace.ResolutionChart.fromShriek U n
  hom_inv_id := by
    apply WeilConjectures.CurveTrace.ResolutionChart.hom_ext U n (WeilConjectures.CurveTrace.ResolutionChart.killed U n)
    change (WeilConjectures.CurveTrace.ResolutionChart.fromShriek U n).hom.app (op U)
      ((WeilConjectures.CurveTrace.ResolutionChart.toShriek U n).hom.app (op U) (WeilConjectures.CurveTrace.ResolutionChart.canonicalSection U n)) = WeilConjectures.CurveTrace.ResolutionChart.canonicalSection U n
    rw [WeilConjectures.CurveTrace.ResolutionChart.toShriek_section, WeilConjectures.CurveTrace.ResolutionChart.fromShriek_section]
  inv_hom_id := by
    apply WeilConjectures.Etale.TorsionColim.hom_ext_eSec
    change (WeilConjectures.CurveTrace.ResolutionChart.toShriek U n).hom.app (op U)
      ((WeilConjectures.CurveTrace.ResolutionChart.fromShriek U n).hom.app (op U) (WeilConjectures.Etale.TorsionColim.eSec U n)) = WeilConjectures.Etale.TorsionColim.eSec U n
    rw [WeilConjectures.CurveTrace.ResolutionChart.fromShriek_section, WeilConjectures.CurveTrace.ResolutionChart.toShriek_section]


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.constructible [IsLocallyNoetherian X] [IsAffine U.left] [NeZero n] :
    FiniteFields.Etale.IsConstructibleTorsion (WeilConjectures.CurveTrace.ResolutionChart.generator U n) :=
  (FiniteFields.Etale.isConstructibleTorsion_iso (WeilConjectures.CurveTrace.ResolutionChart.shriekIso U n)).mpr
    (WeilConjectures.Etale.TorsionColim.isConstructibleTorsion_genSheaf U n)

end WeilConjectures.CurveTrace.ResolutionChart

end


