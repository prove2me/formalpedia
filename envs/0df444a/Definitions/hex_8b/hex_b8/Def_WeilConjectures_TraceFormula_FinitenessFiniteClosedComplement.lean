-- Prove2me | Definitions.hex_8b.hex_b8.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosedComplement
-- name    : WeilConjectures_TraceFormula_FinitenessFiniteClosedComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:57:48.927898+00:00
-- url     : https://prove2.me/theorems/8bb882f2-7a2d-5cb8-837f-8c2bcd512f65
-- title:
--   The pushforward of a constructible torsion sheaf along a closed immersion is constructible
-- statement:
--   Let $X$ be a locally Noetherian scheme and $i\colon Z\to X$ a closed immersion. Sheaves are abelian sheaves on small étale sites; a sheaf is constructible torsion (`IsConstructibleTorsion`) if on every affine open it is finite locally constant on the strata of a finite stratification by immersed subschemes with constructible images.
--
--   The file proves one statement.
--
--   - `TraceFormula.Finiteness.isConstructibleTorsion_pushforward_closedImmersion`: if $G$ is a constructible torsion sheaf on $Z$, then $i_*G$ is a constructible torsion sheaf on $X$.
--
--   **Formalization Note.** The statement is for schemes in universe $0$.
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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Theorems.hex_4c.hex_1d.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_pushforward_closedImmersion_univ
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

section Closed

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

end Closed


theorem _root_.WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_closedImmersion {Z X : Scheme.{0}}
    [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i] {G : FiniteFields.Etale.SmallEtaleAbelianSheaf Z}
    (hG : FiniteFields.Etale.IsConstructibleTorsion G) :
    FiniteFields.Etale.IsConstructibleTorsion ((FiniteFields.Etale.smallEtalePushforward i).obj G) :=
  WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_closedImmersion_univ i hG

end WeilConjectures.TraceFormula.Finiteness

end


