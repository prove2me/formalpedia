-- Prove2me | Definitions.hex_27.hex_63.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageFibreIso
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStageFibreIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T13:15:05.177741+00:00
-- url     : https://prove2.me/theorems/27632d3d-61d8-51f2-99b4-327884c53d43
-- title:
--   For a morphism of schemes over a finite field, base change between two Galois stages commutes with base change along the morphism, for étale schemes over a stage of the target
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, and $c\colon Y\to\operatorname{Spec}k$, $g\colon X\to Y$ morphisms of schemes. The diagram `finishBase_etaleSystem c` sends a finite Galois subextension $L$ of $\bar k/k$ to $Y_L=Y\times_k\operatorname{Spec}L$ as an étale scheme over $Y$, and `finishBase_totalEtaleSystem c g` is its base change along $g$, with values $X_L$; `finishBase_fibreStageMap c g i` is the morphism $X_L\to Y_L$, and for an étale scheme $V$ over $Y_L$, `finishBase_fibreObject c g i V` is its base change to $X_L$.
--
--   The file contains one definition.
--
--   - `TraceFormula.Glue.finishBase_stageFibreIso`: for a morphism of indices $a\colon j\to i$ (corresponding to $L\subseteq L'$) and an étale scheme $V$ over $Y_L$, the isomorphism of étale schemes over $X_{L'}$ between the base change along the transition map $X_{L'}\to X_L$ of `finishBase_fibreObject c g i V`, and the base change along `finishBase_fibreStageMap c g j` of the base change of $V$ along the transition map $Y_{L'}\to Y_L$. It is composed of two isomorphisms for base change along a composite and of the commutativity of the square of transition maps.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ in `Type`. The file declares $g$ proper as a variable; the compiled definition does not carry this hypothesis. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[IsProper g]` is not a hypothesis of `finishBase_stageFibreIso`.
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
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback
import Definitions.hex_37.hex_37.Def_WeilConjectures_Etale_ProLimitBase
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
  (c : Y ⟶ Spec (.of k)) (g : X ⟶ Y) [IsProper g]
  {i j : WeilConjectures.TraceFormula.Glue.finishBase_index k} (a : j ⟶ i)
  (V : ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).left.Etale)


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_stageFibreIso :
    (FiniteFields.Etale.smallEtaleBaseChange ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).map a).left).obj
        (WeilConjectures.TraceFormula.Glue.finishBase_fibreObject c g i V) ≅
      (FiniteFields.Etale.smallEtaleBaseChange (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g j)).obj
        ((FiniteFields.Etale.smallEtaleBaseChange ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map a).left).obj V) :=
  (WeilConjectures.Etale.CohPb.bcComp ((WeilConjectures.TraceFormula.Glue.finishBase_totalEtaleSystem c g).map a).left (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g i)).symm.app V ≪≫
    (eqToIso (congrArg FiniteFields.Etale.smallEtaleBaseChange (WeilConjectures.Etale.ProLim.isPullback_bcSys_map g (WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c) a).w)).app V ≪≫
      (WeilConjectures.Etale.CohPb.bcComp (WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g j) ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).map a).left).app V

end WeilConjectures.TraceFormula.Glue

end


