-- Prove2me | Definitions.hex_5b.hex_d9.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFibreLimitSquare
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFibreLimitSquare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T11:32:21.639365+00:00
-- url     : https://prove2.me/theorems/5bd9b7b1-d596-5e75-a29e-e5df9c54fa5f
-- title:
--   For a morphism of schemes over a finite field, the projections from the base changes to an algebraic closure to the Galois stages commute with the maps induced by the morphism
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, and $c\colon Y\to\operatorname{Spec}k$, $g\colon X\to Y$ morphisms of schemes. The diagram `finishBase_etaleSystem c` sends a finite Galois subextension $L$ of $\bar k/k$ to $Y_L=Y\times_k\operatorname{Spec}L$ as an étale scheme over $Y$, and `finishBase_totalEtaleSystem c g` is its base change along $g$, with values $X_L$; for an index $i$, `finishBase_fibreStageMap c g i` is the morphism $X_L\to Y_L$. Let `finishBase_geometricCone c` and `finishBase_totalCone c g` be the cones with vertices $Y_{\bar k}$ and $X\times_YY_{\bar k}$ over the underlying diagrams of schemes.
--
--   The file contains one theorem.
--
--   - `TraceFormula.Glue.finishBase_fibreLimit_square`: for every index $i$, the leg of `finishBase_totalCone c g` at $i$ followed by `finishBase_fibreStageMap c g i` equals the second projection $X\times_YY_{\bar k}\to Y_{\bar k}$ followed by the leg of `finishBase_geometricCone c` at $i$.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ in `Type`. No hypothesis on $c$ or $g$ is made.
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
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_37.hex_37.Def_WeilConjectures_Etale_ProLimitBase
import Definitions.hex_04.hex_30.Def_WeilConjectures_Etale_PullbackLimit
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
import Definitions.hex_2e.hex_42.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullOver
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
  (c : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (i : WeilConjectures.TraceFormula.Glue.finishBase_index k)


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_fibreLimit_square :
    (WeilConjectures.TraceFormula.Glue.finishBase_totalCone c g).π.app i ≫ WeilConjectures.TraceFormula.Glue.finishBase_fibreStageMap c g i =
      pullback.snd g (pullback.fst c (WeilConjectures.Etale.toBase k)) ≫ (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c).π.app i := by
  change (WeilConjectures.Etale.ProLim.bcCone (cD := WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c) g (WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c)
    (pullback.fst c (WeilConjectures.Etale.toBase k)) (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_over c)).π.app i ≫
      pullback.fst ((WeilConjectures.TraceFormula.Glue.finishBase_etaleSystem c).obj i).hom g = _
  rw [WeilConjectures.Etale.ProLim.bcCone_π_app, Category.assoc, pullbackSymmetry_hom_comp_fst, WeilConjectures.Etale.pbConeπ_snd]

end WeilConjectures.TraceFormula.Glue

end


