-- Prove2me | Definitions.hex_7c.hex_20.Def_FiniteFields_Etale_ConstantPullbackComplement
-- name    : FiniteFields_Etale_ConstantPullbackComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:17.445469+00:00
-- url     : https://prove2.me/theorems/7c2056df-874c-50f4-8901-97834276df92
-- title:
--   Adjunction between the pulled-back constant sheaf and global sections on the small étale site
-- statement:
--   Let $f\colon X\to Y$ be a morphism of schemes (in a fixed universe $u$). Abelian sheaves are taken on the small étale sites, with values in abelian groups of universe $u+1$.
--
--   The file contains one definition.
--
--   - `smallEtalePullbackConstantAdjunction`: the adjunction whose left adjoint sends an abelian group $A$ to $f^*(\underline{A}_Y)$, the pullback along $f$ of the constant sheaf on $Y$, and whose right adjoint sends a sheaf $F$ on $X$ to its sections $F(X)$ over the terminal object of the small étale site of $X$.
--
--   It is obtained by composing the adjunction (constant sheaf) $\dashv$ (sections over the terminal object) on $Y$ with the adjunction $f^*\dashv f_*$, and then replacing the right adjoint $F\mapsto (f_*F)(Y)$ by $F\mapsto F(X)$ through the canonical isomorphism between them.
--
--   **Formalization Note.** The terminal object is `⊤_ (SmallEtaleSite X)`; no identification of $f^*\underline{A}_Y$ with $\underline{A}_X$ is stated in this file.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace FiniteFields.Etale

open AlgebraicGeometry CategoryTheory.Limits

universe u

set_option backward.isDefEq.respectTransparency.types false

 def smallEtalePullbackConstantAdjunction {X Y : Scheme.{u}} (f : X ⟶ Y) :
    constantSheaf (FiniteFields.Etale.smallEtaleSiteTopology Y) Ab.{u + 1} ⋙ FiniteFields.Etale.smallEtalePullback f ⊣
      (sheafSections (FiniteFields.Etale.smallEtaleSiteTopology X) Ab.{u + 1}).obj
        (Opposite.op (⊤_ FiniteFields.Etale.SmallEtaleSite X)) :=
  Adjunction.ofNatIsoRight
    ((constantSheafAdj (FiniteFields.Etale.smallEtaleSiteTopology Y) Ab.{u + 1} terminalIsTerminal).comp
      (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction f))
    (FiniteFields.Etale.smallEtalePushforwardTerminalSectionsIso f)

end FiniteFields.Etale

end


