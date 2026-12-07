-- Prove2me | Definitions.hex_66.hex_6a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseProLimSetup
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseProLimSetup
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:31:26.558586+00:00
-- url     : https://prove2.me/theorems/666a3f20-4e58-50fd-9ad5-c83af8e1f937
-- title:
--   Instances: in the diagram of spectra of the finite Galois subextensions of an algebraic closure of a finite field, the schemes are affine and the transition morphisms are affine
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$. The diagram `finishBase_ringDiagram k` sends a finite Galois subextension $L$ of $\bar k/k$ to the ring $L$ and an inclusion $L\subseteq M$ to the inclusion of rings. The index category `finishBase_index k` is the opposite of the category of these subextensions, and `finishBase_etaleDiagram k` is the diagram $L\mapsto\operatorname{Spec}L$ on it, with values in étale schemes over $\operatorname{Spec}k$.
--
--   - `TraceFormula.Glue.finishBase_stage_isAffine`: for every index $i$, the scheme underlying the value of `finishBase_etaleDiagram` at $i$ is affine. Registered as an instance.
--   - `TraceFormula.Glue.finishBase_stage_transition_affine`: for every morphism of indices, the morphism of schemes underlying the corresponding transition map is affine. Registered as an instance.
--
--   **Formalization Note.** $k$ is in `Type`. The file contains these two instances only; the name of the bundle refers to the limit they prepare, which is not formed here.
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
import Definitions.hex_75.hex_02.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRingDiagram
import Definitions.hex_1f.hex_e4.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSpecCone
import Definitions.hex_77.hex_9a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStage
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry


namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Finite k]


instance _root_.WeilConjectures.TraceFormula.Glue.finishBase_stage_isAffine (i : WeilConjectures.TraceFormula.Glue.finishBase_index k) :
    IsAffine ((WeilConjectures.TraceFormula.Glue.finishBase_etaleDiagram k).obj i).left := by
  change IsAffine (Spec (.of i.unop))
  infer_instance


instance _root_.WeilConjectures.TraceFormula.Glue.finishBase_stage_transition_affine {i j : WeilConjectures.TraceFormula.Glue.finishBase_index k} (a : i ⟶ j) :
    IsAffineHom ((WeilConjectures.TraceFormula.Glue.finishBase_etaleDiagram k).map a).left := by
  change IsAffineHom ((WeilConjectures.TraceFormula.Glue.finishBase_specDiagram k).map a)
  change IsAffineHom (Spec.map ((WeilConjectures.TraceFormula.Glue.finishBase_ringDiagram k).op.map a).unop)
  infer_instance

end WeilConjectures.TraceFormula.Glue

end


