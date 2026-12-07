-- Prove2me | Definitions.hex_2c.hex_9c.Def_FiniteFields_Etale_FunctorialityComplement
-- name    : FiniteFields_Etale_FunctorialityComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:18.242483+00:00
-- url     : https://prove2.me/theorems/2c9cce34-4109-533c-8db9-27924dcb904e
-- title:
--   Base change of the small étale site along the identity is isomorphic to the identity functor
-- statement:
--   Let $X$ be a scheme. For a morphism $f\colon X'\to X$, base change $U\mapsto U\times_X X'$ is a functor from the small étale site of $X$ to that of $X'$.
--
--   The file contains one definition.
--
--   - `smallEtaleBaseChangeIdIso`: a natural isomorphism between base change along the identity $\mathrm{id}_X$ and the identity functor of the small étale site of $X$.
--
--   It is built from the isomorphism $U\times_X X\cong U$ in the category of schemes over $X$, transported to étale $X$-schemes through the fully faithful forgetful functor.
--
--   **Formalization Note.** The small étale site is the category of étale $X$-schemes `Scheme.Etale X`; the isomorphism is obtained by cancelling the forgetful functor to `Over X`, which is full and faithful.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace FiniteFields.Etale

open AlgebraicGeometry CategoryTheory.Limits CategoryTheory.MorphismProperty

universe u

set_option backward.isDefEq.respectTransparency.types false

 def smallEtaleBaseChangeIdIso (X : Scheme.{u}) :
    FiniteFields.Etale.smallEtaleBaseChange (𝟙 X) ≅
      (𝟭 _ : FiniteFields.Etale.SmallEtaleSite X ⥤ FiniteFields.Etale.SmallEtaleSite X) := by
  letI : (Scheme.Etale.forget X).Full :=
    (Scheme.Etale.forgetFullyFaithful X).full
  letI : (Scheme.Etale.forget X).Faithful :=
    (Scheme.Etale.forgetFullyFaithful X).faithful
  exact Functor.fullyFaithfulCancelRight (Scheme.Etale.forget X) <|
      MorphismProperty.Over.pullbackCompForgetIso
          (P := @AlgebraicGeometry.Etale) (Q := ⊤) (𝟙 X) ≪≫
        Functor.isoWhiskerLeft (Scheme.Etale.forget X) CategoryTheory.Over.pullbackId ≪≫
        Functor.rightUnitor (Scheme.Etale.forget X) ≪≫
        (Functor.leftUnitor (Scheme.Etale.forget X)).symm

end FiniteFields.Etale

end


