-- Prove2me | Definitions.hex_d0.hex_2a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFibreObjects
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFibreObjects
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T11:31:57.318417+00:00
-- url     : https://prove2.me/theorems/d02a8b58-4bb2-5683-9e98-8368904bd486
-- title:
--   For a proper morphism of schemes over a finite field, base change to the source preserves compactness and quasi-separatedness of étale schemes over a Galois stage of the target
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, and $c\colon Y\to\operatorname{Spec}k$, $g\colon X\to Y$ morphisms of schemes. The diagram `finishBase_etaleSystem c` sends a finite Galois subextension $L$ of $\bar k/k$ to $Y_L=Y\times_k\operatorname{Spec}L$ as an étale scheme over $Y$, and `finishBase_totalEtaleSystem c g` is its base change along $g$, with values $X_L$; for an index $i$, `finishBase_fibreStageMap c g i` is the morphism $X_L\to Y_L$. Let $i$ be an index and $V$ an étale scheme over $Y_L$.
--
--   - `TraceFormula.Glue.finishBase_fibreObject`: the étale scheme over $X_L$ obtained from $V$ by base change along `finishBase_fibreStageMap c g i` (an abbreviation).
--   - `TraceFormula.Glue.finishBase_fibreObject_compact`: if $g$ is proper and the underlying space of $V$ is compact, the underlying space of `finishBase_fibreObject` is compact. Registered as an instance.
--   - `TraceFormula.Glue.finishBase_fibreObject_qs`: if $g$ is proper and the underlying space of $V$ is quasi-separated, the underlying space of `finishBase_fibreObject` is quasi-separated. Registered as an instance.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ in `Type`. The compiled abbreviation does not carry the hypothesis that $g$ is proper. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[IsProper g]` is not a hypothesis of `finishBase_fibreObject`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
import Definitions.hex_16.hex_98.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageSquare
import Definitions.hex_43.hex_51.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalCone
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) (g : X ⟶ Y) [IsProper g] (i : WeilConjectures.TraceFormula.Glue.finishBase_index k)
  (V : ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).left.Etale)


abbrev _root_.WeilConjectures.TraceFormula.Glue.finishBase_fibreObject : ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).obj i).left.Etale :=
  (FiniteFields.Etale.smallEtaleBaseChange (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g i)).obj V


instance _root_.WeilConjectures.TraceFormula.Glue.finishBase_fibreObject_compact [CompactSpace V.left] :
    CompactSpace (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V).left := by
  haveI : IsProper (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g i) :=
    MorphismProperty.of_isPullback (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageSquare c g i) inferInstance
  have : CompactSpace ((𝟭 Scheme).obj V.left) := inferInstanceAs (CompactSpace V.left)
  change CompactSpace ↥(pullback V.hom (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g i))
  infer_instance


instance _root_.WeilConjectures.TraceFormula.Glue.finishBase_fibreObject_qs [QuasiSeparatedSpace V.left] :
    QuasiSeparatedSpace (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V).left := by
  haveI : IsProper (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g i) :=
    MorphismProperty.of_isPullback (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageSquare c g i) inferInstance
  have : QuasiSeparatedSpace ((𝟭 Scheme).obj V.left) := inferInstanceAs (QuasiSeparatedSpace V.left)
  change QuasiSeparatedSpace ↥(pullback V.hom (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g i))
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst V.hom (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g i))

end WeilConjectures.TraceFormula.Glue

end


