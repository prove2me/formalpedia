-- Prove2me | Definitions.hex_a5.hex_77.Def_WeilConjectures_CurveTrace_TraceClosedShriek
-- name    : WeilConjectures_CurveTrace_TraceClosedShriek
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:56:18.766927+00:00
-- url     : https://prove2.me/theorems/a577da6b-e90a-5372-b3e9-c15137f8d809
-- title:
--   Extension by zero of a pushforward from a closed subscheme contained in an open subscheme
-- statement:
--   Let $\iota:U\to X$ be an open immersion and $i':Z\to U$ a closed immersion such that $i'\iota$ is a closed immersion. For an abelian sheaf $G$ on $Z_{\mathrm{et}}$, the restriction of $\iota_!\,i'_*G$ to the open complement of $Z$ in $X$ is zero, and `closedShriekPullIso` identifies $(i'\iota)^*\iota_!\,i'_*$ with the identity; the fibre product of the complement with $Z$ is empty (instance `isEmpty_pullback_fst_jCompl`). These are steps towards $\iota_!\,i'_*\cong(i'\iota)_*$.
-- source:
--   SGA 4, exposé XVII, 5.1 (extension by zero), as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_10.hex_11.Def_WeilConjectures_Etale_ClosedLift
import Definitions.hex_b8.hex_0d.Def_WeilConjectures_Etale_ClosedLiftEq
import Definitions.hex_3e.hex_a6.Def_WeilConjectures_Etale_ClosedPushforward
import Definitions.hex_1e.hex_cd.Def_WeilConjectures_Etale_CounitFiber
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_70.hex_aa.Def_WeilConjectures_Etale_StandardEtaleLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero of a pushforward from a closed subscheme contained in an open subscheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section ShriekPush

variable {Zb Ub Xb : Scheme.{0}} (i' : Zb ⟶ Ub) [IsClosedImmersion i'] (ι : Ub ⟶ Xb)
  [IsOpenImmersion ι] [IsClosedImmersion (i' ≫ ι)]

/-- The complement of `Z` in `X` does not meet `Z`. -/
instance isEmpty_pullback_fst_jCompl :
    IsEmpty ↑(pullback (pullback.fst ι (jCompl (i' ≫ ι))) i') := by
  haveI := isEmpty_pullback_comp (jCompl (i' ≫ ι)) (i' ≫ ι) (pullback.snd ι (jCompl (i' ≫ ι)))
  exact Function.isEmpty ⇑(pullback.map (pullback.fst ι (jCompl (i' ≫ ι))) i'
    (pullback.snd ι (jCompl (i' ≫ ι)) ≫ jCompl (i' ≫ ι)) (i' ≫ ι) (𝟙 _) (𝟙 _) ι
    (by rw [Category.id_comp]; exact pullback.condition) (by rw [Category.id_comp]))

theorem isZero_restr_shriek_push (G : SmallEtaleAbelianSheaf Zb) :
    IsZero ((restr (jCompl (i' ≫ ι))).obj ((shriek ι).obj ((smallEtalePushforward i').obj G))) := by
  have h₁ : IsZero ((restr (pullback.fst ι (jCompl (i' ≫ ι)))).obj ((smallEtalePushforward i').obj G)) :=
    isZero_restr_pushforward (pullback.fst ι (jCompl (i' ≫ ι))) i' G
  have h₂ : IsZero ((smallEtalePullback (pullback.fst ι (jCompl (i' ≫ ι)))).obj
      ((smallEtalePushforward i').obj G)) :=
    h₁.of_iso ((restrIsoPullback (pullback.fst ι (jCompl (i' ≫ ι)))).app _).symm
  have h₃ : IsZero ((smallEtalePullback (jCompl (i' ≫ ι))).obj
      ((shriek ι).obj ((smallEtalePushforward i').obj G))) :=
    ((shriek (pullback.snd ι (jCompl (i' ≫ ι)))).map_isZero h₂).of_iso
      ((shriekBaseChangeIso ι (jCompl (i' ≫ ι))).app _)
  exact h₃.of_iso ((restrIsoPullback (jCompl (i' ≫ ι))).app _)

/-- `(i' ≫ ι)^* ι_! i'_* ≅ 𝟭`. -/
def closedShriekPullIso :
    (smallEtalePushforward i' ⋙ shriek ι) ⋙ smallEtalePullback (i' ≫ ι) ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft _ (smallEtalePullbackComp i' ι) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (smallEtalePushforward i')
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Functor.isoWhiskerLeft (shriek ι) (restrIsoPullback ι).symm ≪≫
          (asIso (shriekAdj ι).unit).symm) (smallEtalePullback i') ≪≫ Functor.leftUnitor _) ≪≫
    asIso (smallEtalePullbackPushforwardAdjunction i').counit

end ShriekPush

end WeilConjectures.Etale


