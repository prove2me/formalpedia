-- Prove2me | Definitions.hex_4e.hex_f4.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalSetup
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalSetup
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T09:07:50.938141+00:00
-- url     : https://prove2.me/theorems/4ef479c6-f861-5b30-970c-1cdc4b65194b
-- title:
--   An instance: the base changes of an affine scheme over a finite field to the finite Galois subextensions of an algebraic closure are affine
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$ and $c\colon Y\to\operatorname{Spec}k$ a morphism of schemes, with base change $Y_{\bar k}$. The diagram `finishBase_etaleSystem c` sends a finite Galois subextension $L$ of $\bar k/k$ to $Y\times_k\operatorname{Spec}L$ as an étale scheme over $Y$, and `finishBase_geometricCone c` is the cone over its underlying diagram of schemes with vertex $Y_{\bar k}$.
--
--   The file contains one instance.
--
--   - `TraceFormula.Glue.finishBase_affineBase_stage`: if $Y$ is affine, then for every index $i$ the scheme underlying the value of `finishBase_etaleSystem c` at $i$, that is $Y\times_k\operatorname{Spec}L$, is affine.
--
--   **Formalization Note.** $Y$ is in universe $0$, $k$ in `Type`. The name of the bundle is that of the file it was cut from and is broader than its content.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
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
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
import Definitions.hex_1f.hex_e4.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSpecCone
import Definitions.hex_77.hex_9a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStage
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {Y : Scheme.{0}} (c : Y ⟶ Spec (.of k)) [IsAffine Y]


instance _root_.WeilConjectures.TraceFormula.Glue.finishBase_affineBase_stage (i : WeilConjectures.TraceFormula.Glue.finishBase_index k) :
    IsAffine ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).left := by
  change IsAffine (pullback (WeilConjectures.TraceFormula.Glue.finishBase_stageMap k i) c)
  haveI : IsAffineHom (WeilConjectures.TraceFormula.Glue.finishBase_stageMap k i) := by
    change IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k i.unop)))
    infer_instance
  exact isAffine_of_isAffineHom (pullback.snd (WeilConjectures.TraceFormula.Glue.finishBase_stageMap k i) c)

end WeilConjectures.TraceFormula.Glue

end


