-- Prove2me | Definitions.hex_fa.hex_0c.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy1
-- name    : WeilConjectures_HigherDirectImage_CurveDivMVHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:11:34.852728+00:00
-- url     : https://prove2.me/theorems/fa0c0730-821b-57d4-8ada-4239e4f55cce
-- title:
--   The Mayer–Vietoris unit as a rational function
-- statement:
--   Let $c:X\to\operatorname{Spec}k$ be a curve: $k$ algebraically closed, $c$ proper and smooth of relative dimension $1$, $X$ integral, with function field $K(X)$. For a Zariski cover $X=U\cup V$, the Mayer–Vietoris sequence $0\to\mathbb Z[U\cap V]\to\mathbb Z[U]\oplus\mathbb Z[V]\to\mathbb Z[X]\to0$ of free sheaves on $X_{\text{ét}}$ gives a boundary $\delta_{MV}$; for a unit $t$ on $U\cap V$, $\delta_{MV}(t)\in H^1(X,\mathbb G_m)$ (Lean `mvGmExt`, `mvGmClass`). The unit $t|_{U\cap V}$, mapped to the sheaf $g_*\mathbb G_{m,K(X)}$, is the restriction of the global unit `mvFunc`.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.HigherDirectImage.Curve.genericLift_appTop` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI), the fundamental exact sequence, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_df.hex_74.Thm_WeilConjectures_HigherDirectImage_Curve_genericLift_appTop
import Definitions.hex_72.hex_2b.Def_WeilConjectures_HigherDirectImage_CurveDivMV

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Mayer–Vietoris unit as a rational function -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Free
universe u
variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}]

end Free

variable {X : Scheme.{0}}

variable [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]

section Construction

variable (U V : X.Opens) (t : Γ(V.toScheme, ⊤)) (ht : IsUnit ((mvInterToV U V).appTop t))
  (xpt : (etalePt (kPts c)).obj (termObj X)) (hxV : xpt.1 (default : Spec (.of k)) ∈ V)
  (hxU : ∀ y : X, y ∉ U ↔ y = xpt.1 (default : Spec (.of k)))
  (hord : Ideal.span {germAt V t _ hxV} = IsLocalRing.maximalIdeal _)

lemma incl_mvUnit :
    (incl X).hom.app (op (etaleInter (opensEt U) (opensEt V))) (Gm.mk X (mvUnit U V t ht)) =
      (Gpush X).obj.map (toTermObj (etaleInter (opensEt U) (opensEt V))).op
        (globalUnit X (mvFunc c V t xpt hxV hord)) := by
  set W := etaleInter (opensEt U) (opensEt V)
  set sV := V.fromSpecStalkOfMem _ (genericPoint_mem_of hxV)
  apply Gm.unit_injective
  apply Units.ext
  rw [incl_unit]
  change (pullback.fst W.hom (genericMap X)).appTop ((mvInterToV U V).appTop t) =
    ((smallEtaleBaseChange (genericMap X)).map (toTermObj W)).left.appTop
      ((pullback.snd (termObj X).hom (genericMap X)).appTop
        ((Scheme.ΓSpecIso X.functionField).inv (funcOf V t (genericPoint_mem_of hxV))))
  have e1 := congrArg (fun φ ↦ φ.hom ((Scheme.ΓSpecIso X.functionField).inv
      (funcOf V t (genericPoint_mem_of hxV))))
    (Scheme.Hom.comp_appTop ((smallEtaleBaseChange (genericMap X)).map (toTermObj W)).left
      (pullback.snd (termObj X).hom (genericMap X)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1
  erw [← e1]
  rw [baseChange_map_snd, ← WeilConjectures.HigherDirectImage.Curve.genericLift_appTop V t (genericPoint_mem_of hxV), Iso.hom_inv_id_apply]
  have e3 : pullback.fst W.hom (genericMap X) ≫ mvInterToV U V =
      pullback.snd W.hom (genericMap X) ≫ sV := by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
    have hw : mvInterToV U V ≫ V.ι = W.hom :=
      MorphismProperty.Over.w (pullback.snd (toTermObj (opensEt U)) (toTermObj (opensEt V)))
    rw [hw, pullback.condition]
  have e4 := congrArg (fun φ ↦ (Scheme.Hom.appTop φ).hom t) e3
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at e4
  exact e4

variable (hUV : U ⊔ V = ⊤)

end Construction

section Main

variable [IsProper c]

variable (U V : X.Opens) (hUV : U ⊔ V = ⊤) (t : Γ(V.toScheme, ⊤))
  (ht : IsUnit ((mvInterToV U V).appTop t)) {x : X} (hxV : x ∈ V) (hxU : ∀ y : X, y ∉ U ↔ y = x)
  (hord : Ideal.span {germAt V t x hxV} = IsLocalRing.maximalIdeal (X.presheaf.stalk x))

end Main

end WeilConjectures.HigherDirectImage.Curve


