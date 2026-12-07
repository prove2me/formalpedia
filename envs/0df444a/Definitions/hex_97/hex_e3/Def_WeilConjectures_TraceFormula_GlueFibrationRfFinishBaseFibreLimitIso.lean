-- Prove2me | Definitions.hex_97.hex_e3.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFibreLimitIso
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFibreLimitIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T13:14:51.665955+00:00
-- url     : https://prove2.me/theorems/97e3a3bb-5018-5b92-accb-983429bcbd51
-- title:
--   For a morphism of schemes over a finite field, base change to the geometric level commutes with base change along the morphism, for étale schemes over a Galois stage of the target
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, and $c\colon Y\to\operatorname{Spec}k$, $g\colon X\to Y$ morphisms of schemes. The diagram `finishBase_etaleSystem c` sends a finite Galois subextension $L$ of $\bar k/k$ to $Y_L=Y\times_k\operatorname{Spec}L$ as an étale scheme over $Y$, and `finishBase_totalEtaleSystem c g` is its base change along $g$, with values $X_L$; `finishBase_fibreStageMap c g i` is the morphism $X_L\to Y_L$, and for an étale scheme $V$ over $Y_L$, `finishBase_fibreObject c g i V` is its base change to $X_L$. For a cone over the diagram of stages, `limObj` at an index $i$ sends an étale scheme over the stage to its base change to the vertex of the cone; the cones `finishBase_geometricCone c` and `finishBase_totalCone c g` have vertices $Y_{\bar k}$ and $X\times_YY_{\bar k}$.
--
--   The file contains one definition.
--
--   - `TraceFormula.Glue.finishBase_fibreLimitIso`: for an index $i$ and an étale scheme $V$ over $Y_L$, the isomorphism of étale schemes over $X\times_YY_{\bar k}$ between `limObj` of `finishBase_fibreObject c g i V` for `finishBase_totalCone c g`, and the base change along the second projection $X\times_YY_{\bar k}\to Y_{\bar k}$ of `limObj` of $V$ for `finishBase_geometricCone c`. It is composed of two isomorphisms for base change along a composite and of the equality `finishBase_fibreLimit_square`.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ in `Type`. The file declares $g$ proper as a variable; the compiled definition does not carry this hypothesis. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[IsProper g]` is not a hypothesis of `finishBase_fibreLimitIso`.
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
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_5b.hex_d9.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFibreLimitSquare
import Definitions.hex_d0.hex_2a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFibreObjects
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
import Definitions.hex_16.hex_98.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageSquare
import Definitions.hex_43.hex_51.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseTotalCone
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

open WeilConjectures.Etale.CohPb

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
  (c : Y ⟶ Spec (.of k)) (g : X ⟶ Y) [IsProper g] (i : WeilConjectures.TraceFormula.Glue.finishBase_index k)
  (V : ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).left.Etale)


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_fibreLimitIso :
    WeilConjectures.Etale.ProLim.limObj (c := WeilConjectures.TraceFormula.Glue.finishBase_totalCone c g) i (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V) ≅
      (FiniteFields.Etale.smallEtaleBaseChange (pullback.snd g (pullback.fst c (WeilConjectures.Etale.toBase k)))).obj
        (WeilConjectures.Etale.ProLim.limObj (c := WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c) i V) :=
  ((WeilConjectures.Etale.CohPb.bcComp ((WeilConjectures.TraceFormula.Glue.finishBase_totalCone c g).π.app i) (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g i)).symm.app V) ≪≫
    (eqToIso (congrArg FiniteFields.Etale.smallEtaleBaseChange (WeilConjectures.TraceFormula.Glue.finishBase_fibreLimit_square c g i))).app V ≪≫
      (WeilConjectures.Etale.CohPb.bcComp (pullback.snd g (pullback.fst c (WeilConjectures.Etale.toBase k)))
        ((WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c).π.app i)).app V

end WeilConjectures.TraceFormula.Glue

end


