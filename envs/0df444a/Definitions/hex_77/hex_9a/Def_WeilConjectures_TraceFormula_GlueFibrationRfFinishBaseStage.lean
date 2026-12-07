-- Prove2me | Definitions.hex_77.hex_9a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStage
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStage
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:23:37.640302+00:00
-- url     : https://prove2.me/theorems/779aec15-8c48-5f44-9a4a-b02848c9a44c
-- title:
--   The spectra of the finite Galois subextensions of a finite field as a diagram of étale schemes over its spectrum
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$. The finite Galois intermediate fields of $\bar k/k$ form a diagram of commutative rings (`finishBase_ringDiagram k`) with a cocone of vertex $\bar k$ (`finishBase_ringCocone k`); applying $\operatorname{Spec}$ gives a diagram of schemes (`finishBase_specDiagram k`) with a cone of vertex $\operatorname{Spec}\bar k$ (`finishBase_specCone k`).
--
--   - `finishBase_stageMap`: for a finite Galois intermediate field $L$, the structure morphism $\operatorname{Spec}L\to\operatorname{Spec}k$.
--   - `finishBase_stageMap_etale`: it is étale.
--   - `finishBase_stageMap_naturality`: the transition maps of the diagram of spectra commute with the structure morphisms.
--   - `finishBase_etaleDiagram`: the diagram $L\mapsto\operatorname{Spec}L$ as a functor to étale schemes over $\operatorname{Spec}k$. All declarations are in the namespace `TraceFormula.Glue`.
--
--   **Formalization Note.** $k$ is in `Type`; the index category is `finishBase_index k`, the opposite of the ordered set of finite Galois intermediate fields. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite k]` is not a hypothesis of `finishBase_stageMap`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Definitions.hex_ff.hex_da.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseEtale
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_75.hex_02.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingDiagram
import Definitions.hex_1f.hex_e4.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSpecCone
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry


namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Finite k]


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_stageMap (i : WeilConjectures.TraceFormula.Glue.finishBase_index k) :
    (WeilConjectures.TraceFormula.Glue.finishBase_specDiagram k).obj i ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k i.unop))


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_stageMap_etale (i : WeilConjectures.TraceFormula.Glue.finishBase_index k) :
    AlgebraicGeometry.Etale (WeilConjectures.TraceFormula.Glue.finishBase_stageMap k i) := by
  letI : Algebra.Etale k i.unop := WeilConjectures.TraceFormula.Glue.finishBase_finite_extension_etale k i.unop
  exact (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).mpr
    (RingHom.etale_algebraMap.2 (WeilConjectures.TraceFormula.Glue.finishBase_finite_extension_etale k i.unop))


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_stageMap_naturality {i j : WeilConjectures.TraceFormula.Glue.finishBase_index k} (a : i ⟶ j) :
    (WeilConjectures.TraceFormula.Glue.finishBase_specDiagram k).map a ≫ WeilConjectures.TraceFormula.Glue.finishBase_stageMap k j = WeilConjectures.TraceFormula.Glue.finishBase_stageMap k i := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  erw [← Spec.map_comp]
  congr 1


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_etaleDiagram : WeilConjectures.TraceFormula.Glue.finishBase_index k ⥤ (Spec (.of k)).Etale where
  obj i := MorphismProperty.Over.mk ⊤ (WeilConjectures.TraceFormula.Glue.finishBase_stageMap k i) (WeilConjectures.TraceFormula.Glue.finishBase_stageMap_etale k i)
  map a := MorphismProperty.Over.homMk ((WeilConjectures.TraceFormula.Glue.finishBase_specDiagram k).map a)
    (WeilConjectures.TraceFormula.Glue.finishBase_stageMap_naturality k a) trivial
  map_id i := by apply MorphismProperty.Over.Hom.ext; exact (WeilConjectures.TraceFormula.Glue.finishBase_specDiagram k).map_id i
  map_comp a b := by apply MorphismProperty.Over.Hom.ext; exact (WeilConjectures.TraceFormula.Glue.finishBase_specDiagram k).map_comp a b

end WeilConjectures.TraceFormula.Glue

end


