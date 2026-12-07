-- Prove2me | Definitions.hex_0c.hex_6e.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRawLanHigherBC
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseRawLanHigherBC
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:57:10.560678+00:00
-- url     : https://prove2.me/theorems/0c6ec0c1-d112-587b-a9eb-e564eb598ae6
-- title:
--   The base change map of presheaves of relative cohomology, transposed through left Kan extension
-- statement:
--   Consider a cartesian square of schemes with $f\colon X\to Y$, $p\colon Y_b\to Y$, $f_b\colon X_b\to Y_b$ and $P\colon X_b\to X$. For an abelian sheaf $G$ on the small étale site of $X$ and $q\ge0$, `relHPre f q G` is the presheaf $U\mapsto\operatorname{Ext}^q(\mathbb Z[X\times_YU],G)$ on étale $Y$-schemes, whose sheafification is the higher direct image $R^qf_*G$.
--
--   The file contains one definition.
--
--   - `TraceFormula.Glue.rawLan_relHMate`: the morphism of presheaves on étale $Y_b$-schemes from the left Kan extension, along base change $U\mapsto U\times_YY_b$, of `relHPre f q G` to `relHPre f_b q (P^*G)`, corresponding by adjunction to the pullback maps of relative cohomology presheaves (`relHBaseChangePre`).
--
--   **Formalization Note.** Schemes are in an arbitrary universe $u$ and groups in universe $u+1$. The left Kan extension is taken on presheaves, before sheafification.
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
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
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

variable {X Y Xb Yb : Scheme.{u}} {f : X ⟶ Y} {p : Yb ⟶ Y}
  {fb : Xb ⟶ Yb} {P : Xb ⟶ X} (H : IsPullback P fb f p)


def _root_.WeilConjectures.TraceFormula.Glue.rawLan_relHMate (q : ℕ) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    ((FiniteFields.Etale.smallEtaleBaseChange p).op.lan).obj (WeilConjectures.Etale.relHPre f q G) ⟶
      WeilConjectures.Etale.relHPre fb q ((FiniteFields.Etale.smallEtalePullback P).obj G) :=
  (((FiniteFields.Etale.smallEtaleBaseChange p).op.lanAdjunction Ab.{u + 1}).homEquiv _ _).symm
    (WeilConjectures.Etale.relHBaseChangePre H q G)

end WeilConjectures.TraceFormula.Glue

end


