-- Prove2me | Definitions.hex_10.hex_f7.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRawLanIso
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRawLanIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:57:22.089487+00:00
-- url     : https://prove2.me/theorems/10f7aa3c-aa46-54c3-a3cf-15fd69dac58a
-- title:
--   Pullback of a sheafified presheaf is the sheafification of its left Kan extension along base change
-- statement:
--   Let $p\colon Y_b\to Y$ be a morphism of schemes. Base change $U\mapsto U\times_YY_b$ is a functor from étale $Y$-schemes to étale $Y_b$-schemes, and left Kan extension along it sends presheaves of abelian groups on étale $Y$-schemes to presheaves on étale $Y_b$-schemes.
--
--   - `TraceFormula.Glue.rawLanSheafifyAdj`: the adjunction whose left adjoint is left Kan extension followed by sheafification on $Y_b$, and whose right adjoint is $p_*$ followed by the inclusion of sheaves on $Y$ into presheaves.
--   - `TraceFormula.Glue.rawLanSheafifyIso`: the natural isomorphism between sheafification on $Y$ followed by $p^*$ and left Kan extension followed by sheafification on $Y_b$, obtained by uniqueness of left adjoints.
--
--   **Formalization Note.** Schemes are in universe $u$, abelian groups in universe $u+1$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
set_option autoImplicit false

noncomputable section

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {Y Yb : Scheme.{u}} (p : Yb ⟶ Y)


def _root_.WeilConjectures.TraceFormula.Glue.rawLanSheafifyAdj :
    ((FiniteFields.Etale.smallEtaleBaseChange p).op.lan ⋙
      presheafToSheaf (FiniteFields.Etale.smallEtaleSiteTopology Yb) Ab.{u + 1}) ⊣
    (FiniteFields.Etale.smallEtalePushforward p ⋙ sheafToPresheaf (FiniteFields.Etale.smallEtaleSiteTopology Y) Ab.{u + 1}) :=
  ((((FiniteFields.Etale.smallEtaleBaseChange p).op.lanAdjunction Ab.{u + 1}).comp
    (sheafificationAdjunction _ _)).ofNatIsoRight (Iso.refl _))


def _root_.WeilConjectures.TraceFormula.Glue.rawLanSheafifyIso :
    presheafToSheaf (FiniteFields.Etale.smallEtaleSiteTopology Y) Ab.{u + 1} ⋙ FiniteFields.Etale.smallEtalePullback p ≅
      (FiniteFields.Etale.smallEtaleBaseChange p).op.lan ⋙
        presheafToSheaf (FiniteFields.Etale.smallEtaleSiteTopology Yb) Ab.{u + 1} :=
  ((sheafificationAdjunction _ _).comp (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction p)).leftAdjointUniq
    (WeilConjectures.TraceFormula.Glue.rawLanSheafifyAdj p)

end WeilConjectures.TraceFormula.Glue

end


