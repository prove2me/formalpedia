-- Prove2me | Definitions.hex_f8.hex_3a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullLimit
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullLimit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T09:07:48.250039+00:00
-- url     : https://prove2.me/theorems/f83ab3e7-2365-594e-aedb-e1c58c470741
-- title:
--   The base change of a scheme over a finite field to an algebraic closure is the limit of its base changes to the finite Galois subextensions
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$ and $c\colon Y\to\operatorname{Spec}k$ a morphism of schemes, with base change $Y_{\bar k}$. The diagram `finishBase_etaleSystem c` sends a finite Galois subextension $L$ of $\bar k/k$ to $Y\times_k\operatorname{Spec}L$ as an étale scheme over $Y$, and `finishBase_geometricCone c` is the cone over its underlying diagram of schemes with vertex $Y_{\bar k}$.
--
--   The file contains one definition.
--
--   - `TraceFormula.Glue.finishBase_geometricCone_isLimit`: the cone `finishBase_geometricCone c` is a limit cone in the category of schemes. It is obtained from `Etale.ProLim.isLimitBcCone` (the base change of a limit cone is a limit cone) and from `finishBase_siteCone_isLimit k`.
--
--   **Formalization Note.** $Y$ is in universe $0$, $k$ in `Type`. No hypothesis on $Y$ or $c$ is made.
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
import Definitions.hex_ec.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseIndex
import Definitions.hex_6f.hex_2b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBasePullCone
import Definitions.hex_8b.hex_9b.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSiteCone
import Definitions.hex_77.hex_9a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseStage
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {Y : Scheme.{0}} (c : Y ⟶ Spec (.of k))


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_geometricCone_isLimit : IsLimit (WeilConjectures.TraceFormula.Glue.finishBase_geometricCone c) :=
  WeilConjectures.Etale.ProLim.isLimitBcCone (cD := WeilConjectures.TraceFormula.Glue.finishBase_siteCone k) c (WeilConjectures.TraceFormula.Glue.finishBase_etaleDiagram k)
    (WeilConjectures.Etale.toBase k) (WeilConjectures.TraceFormula.Glue.finishBase_siteCone_over k) (WeilConjectures.TraceFormula.Glue.finishBase_siteCone_isLimit k)

end WeilConjectures.TraceFormula.Glue

end


