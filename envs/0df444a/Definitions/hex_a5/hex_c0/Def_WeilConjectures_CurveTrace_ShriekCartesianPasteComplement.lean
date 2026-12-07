-- Prove2me | Definitions.hex_a5.hex_c0.Def_WeilConjectures_CurveTrace_ShriekCartesianPasteComplement
-- name    : WeilConjectures_CurveTrace_ShriekCartesianPasteComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:55:29.385144+00:00
-- url     : https://prove2.me/theorems/a5c0e029-30bd-502b-b9f3-57bebbe276f4
-- title:
--   Formulas for the base change isomorphism of extension by zero in a cartesian square with étale sides
-- statement:
--   Consider a cartesian square of schemes with $j\colon U\to X$ and $j'\colon P\to Y$ étale, $f\colon Y\to X$ and $p\colon P\to U$, so that $p\,;j=j'\,;f$. Sheaves are abelian sheaves on small étale sites; $j_!$ is extension by zero and $j^{\mathrm r}$ restriction along $j$. Another bundle defines the isomorphisms `restrCartesianPushforwardIso` $\colon j^{\mathrm r}f_*\cong p_*j'^{\mathrm r}$ and `shriekCartesianIso` $\colon f^*j_!\cong j'_!p^*$.
--
--   - `restrCart_inv_app`: the sections over an étale $U$-scheme $W$ of the inverse of the first isomorphism, at a sheaf $G$ on $Y$, are the restriction map of $G$ along the canonical isomorphism of étale $Y$-schemes between $W\times_UP$ and $(W\text{ over }X)\times_XY$.
--   - `restr_map_app`: the sections over $W$ of $j^{\mathrm r}\varphi$ are the sections of $\varphi$ over $W$ viewed as an étale $X$-scheme.
--   - `shriekCart_unit_hom`: for a sheaf $F$ on $U$, the unit $F\to j^{\mathrm r}j_!F$, followed by $j^{\mathrm r}$ of the unit of $(f^*,f_*)$ at $j_!F$, by $j^{\mathrm r}f_*$ of the second isomorphism and by the first isomorphism, equals the unit of $(p^*,p_*)$ at $F$ followed by $p_*$ of the unit $p^*F\to j'^{\mathrm r}j'_!p^*F$.
--
--   **Formalization Note.** Schemes are in universe $0$. The last statement characterizes `shriekCartesianIso` through adjunction units.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_c0.hex_1c.Def_WeilConjectures_CurveTrace_TraceQuarryPastingShriekSite
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ParallelComponents.Pasting

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section

variable {U X Y P : Scheme.{0}} (j : U ⟶ X) [Etale j] (f : Y ⟶ X)
  (p : P ⟶ U) (j' : P ⟶ Y) [Etale j'] (H : IsPullback p j' j f)

theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCart_inv_app (G : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) (W : (FiniteFields.Etale.SmallEtaleSite U)ᵒᵖ) :
    ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j f p j' H).inv.app G).hom.app W =
      G.obj.map ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso j f p j' H).inv.app W.unop).op := rfl


theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.Pasting.restr_map_app {F G : FiniteFields.Etale.SmallEtaleAbelianSheaf X} (φ : F ⟶ G) (W : (FiniteFields.Etale.SmallEtaleSite U)ᵒᵖ) :
    ((WeilConjectures.Etale.restr j).map φ).hom.app W = φ.hom.app (op ((WeilConjectures.Etale.etaleMap j).obj W.unop)) := rfl


theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCart_unit_hom (F : FiniteFields.Etale.SmallEtaleAbelianSheaf U) :
    (WeilConjectures.Etale.shriekAdj j).unit.app F ≫
      (WeilConjectures.Etale.restr j).map ((FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction f).unit.app ((WeilConjectures.Etale.shriek j).obj F)) ≫
      (WeilConjectures.Etale.restr j).map ((FiniteFields.Etale.smallEtalePushforward f).map ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso j f p j' H).hom.app F)) ≫
      (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j f p j' H).hom.app ((WeilConjectures.Etale.shriek j').obj ((FiniteFields.Etale.smallEtalePullback p).obj F)) =
    (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction p).unit.app F ≫
      (FiniteFields.Etale.smallEtalePushforward p).map ((WeilConjectures.Etale.shriekAdj j').unit.app ((FiniteFields.Etale.smallEtalePullback p).obj F)) := by
  have h := WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso_unit j f p j' H F
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Category.assoc] at h
  rw [reassoc_of% h, Iso.inv_hom_id_app]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

end

end WeilConjectures.CurveTrace.ParallelComponents.Pasting

end


