-- Prove2me | Definitions.hex_16.hex_55.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageObjectIso
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageObjectIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T13:52:48.632231+00:00
-- url     : https://prove2.me/theorems/16557c41-bd8f-5223-bd21-9e9948357b14
-- title:
--   For a morphism of schemes over a finite field and an étale scheme over a Galois stage of the target, the stage objects of its base change are isomorphic to the base changes of its stage objects
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, and $c\colon Y\to\operatorname{Spec}k$, $g\colon X\to Y$ morphisms of schemes. The diagram `finishBase_etaleSystem c` sends a finite Galois subextension $L$ of $\bar k/k$ to $Y_L=Y\times_k\operatorname{Spec}L$ as an étale scheme over $Y$, and `finishBase_totalEtaleSystem c g` is its base change along $g$; for an index $i$ and an étale scheme $V$ over $Y_L$, `finishBase_fibreObject c g i V` is the base change of $V$ to $X_L$, and for an index $l$ over $i$, `stageObj i V l` is the base change of $V$ to the stage $l$, regarded as an étale scheme over $Y$ (respectively over $X$).
--
--   The file contains one definition.
--
--   - `TraceFormula.Glue.finishBase_stageObjectIso`: for an index $i$, an étale scheme $V$ over $Y_L$ and an index $l$ over $i$, the isomorphism of étale schemes over $X$ between `stageObj i (finishBase_fibreObject c g i V) l` and the base change along $g$ of `stageObj i V l`, built from `finishBase_stageFibreIso` and the cartesian square `finishBase_fibreStageSquare`.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ in `Type`. The file declares $g$ proper as a variable; the compiled definition does not carry this hypothesis. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[IsProper g]` is not a hypothesis of `finishBase_stageObjectIso`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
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
import Definitions.hex_c0.hex_1c.Def_WeilConjectures_CurveTrace_TraceQuarryPastingShriekSite
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_d0.hex_2a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFibreObjects
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
import Definitions.hex_27.hex_63.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageFibreIso
import Definitions.hex_16.hex_98.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageSquare
import Definitions.hex_43.hex_51.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalCone
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

open WeilConjectures.CurveTrace.ParallelComponents.Pasting

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) (g : X ⟶ Y) [IsProper g]
  (i : WeilConjectures.TraceFormula.Glue.finishBase_index k) (V : ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).left.Etale)
  (l : Over i)


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_stageObjectIso :
    WeilConjectures.Etale.ProLim.stageObj i (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V) l ≅
      (FiniteFields.Etale.smallEtaleBaseChange g).obj (WeilConjectures.Etale.ProLim.stageObj i V l) := by
  letI : Etale ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj l.left).hom :=
    ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj l.left).prop
  letI : Etale ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).obj l.left).hom :=
    ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).obj l.left).prop
  exact (WeilConjectures.Etale.etaleMap ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).obj l.left).hom).mapIso
      (WeilConjectures.TraceFormula.Glue.finishBase_stageFibreIso c g l.hom V) ≪≫
    (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj l.left).hom g
      (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g l.left) ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).obj l.left).hom
      (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageSquare c g l.left).flip).app
        ((FiniteFields.Etale.smallEtaleBaseChange ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map l.hom).left).obj V)

end WeilConjectures.TraceFormula.Glue

end


