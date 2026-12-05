-- Prove2me | Definitions.hex_2e.hex_3f.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy10
-- name    : WeilConjectures_HigherDirectImage_CurveDivMVHeavy10
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:42:07.329838+00:00
-- url     : https://prove2.me/theorems/2e3f58ab-dcad-5fc6-84f0-569a5e2cea61
-- title:
--   The Kummer boundary of the Mayer–Vietoris class generates $H^2(X,\mu_n)$
-- statement:
--   Let $c:X\to\operatorname{Spec}k$ be a curve: $k$ algebraically closed, $c$ proper and smooth of relative dimension $1$, $X$ integral, with function field $K(X)$. For a Zariski cover $X=U\cup V$, the Mayer–Vietoris sequence $0\to\mathbb Z[U\cap V]\to\mathbb Z[U]\oplus\mathbb Z[V]\to\mathbb Z[X]\to0$ of free sheaves on $X_{\text{ét}}$ gives a boundary $\delta_{MV}$; for a unit $t$ on $U\cap V$, $\delta_{MV}(t)\in H^1(X,\mathbb G_m)$ (Lean `mvGmExt`, `mvGmClass`). For $n$ invertible in $k$, the Kummer boundary of $\delta_{MV}(t)$ maps to $-1$ under $H^2(X,\mu_n)\cong\mathbb Z/n$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ), p. 111. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 28.1 (tag 03PL), Kummer sequence, p. 31. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_02.hex_f0.Def_WeilConjectures_Etale_CurveSystemsHeavy2
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2
import Definitions.hex_12.hex_2c.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy9

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Kummer boundary of the Mayer–Vietoris class generates $H^2(X,\mu_n)$ -/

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

variable (hUV : U ⊔ V = ⊤)

end Construction

section Main

variable [IsProper c]

variable (U V : X.Opens) (hUV : U ⊔ V = ⊤) (t : Γ(V.toScheme, ⊤))
  (ht : IsUnit ((mvInterToV U V).appTop t)) {x : X} (hxV : x ∈ V) (hxU : ∀ y : X, y ∉ U ↔ y = x)
  (hord : Ideal.span {germAt V t x hxV} = IsLocalRing.maximalIdeal (X.presheaf.stalk x))

include hxU hord in

theorem H2muEquivZMod_bdry_mvGmClass (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    H2muEquivZMod c n hn (bdry (Kummer.shortExact n (isUnit_natCast c n hn)) 1
      (mvGmClass U V hUV (mvUnit U V t ht))) = -1 := by
  let := ffAlg c
  have := hasPrincipalDivisors_ff c
  set w := (picEquivH1Gm c).symm (mvGmClass U V hUV (mvUnit U V t ht)) with hw
  have h1 : mvGmClass U V hUV (mvUnit U V t ht) = picEquivH1Gm c w := by
    rw [hw, AddEquiv.apply_symm_apply]
  rw [h1, ← picQuotEquivH2mu_mk c n hn, H2muEquivZMod, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
    Curve.picQuotEquiv_mk, hw,
    picDeg_mvGmClass c U V hUV t ht hxV hxU hord]
  simp

end Main

end WeilConjectures.HigherDirectImage.Curve


