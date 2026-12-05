-- Prove2me | Definitions.hex_70.hex_91.Def_WeilConjectures_Etale_GenericLerayHeavy
-- name    : WeilConjectures_Etale_GenericLerayHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:13:07.893648+00:00
-- url     : https://prove2.me/theorems/70916898-0637-59b1-9f04-621d4cd3ca98
-- title:
--   Higher cohomology of $j_*\mathbb G_{m,\eta}$ vanishes on a smooth curve
-- statement:
--   Let $k$ be a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed, and $K(X)$ finite over $k(T)$ for some algebra structure. For $j:\operatorname{Spec}K(X)\to X$ and every $q\ge 0$, $H^{q+1}(X_{ét},j_*\mathbb G_{m,\eta})=0$ (`H_pushforward_Gm_subsingleton`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 68.3 (tag 03RK): $H^p_{ét}(X,j_*\mathbb G_{m,\eta})=0$ for $p\ge 1$, p. 110. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_d0.hex_cf.Thm_WeilConjectures_Etale_H_pushforward_subsingleton
import Theorems.hex_04.hex_91.Thm_WeilConjectures_Etale_ext_subsingleton_of_iso
import Definitions.hex_86.hex_b8.Def_WeilConjectures_Etale_TsenEtaleHeavy
import Definitions.hex_52.hex_2d.Def_WeilConjectures_Etale_GenericLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher cohomology of $j_*\mathbb G_{m,\eta}$ vanishes on a smooth curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

include c in

theorem H_pushforward_Gm_subsingleton [IsAlgClosed k] [Algebra (RatFunc k) X.functionField]
    [FiniteDimensional (RatFunc k) X.functionField] (q : ℕ) :
    Subsingleton (((smallEtalePushforward (genericMap X)).obj
      (Gm (Spec X.functionField))).H (q + 1)) := by
  refine H_pushforward_subsingleton (f := genericMap X) (chartBasis_covering c) ⟨fun q ↦
    GaloisCech.H_Gm_subsingleton k X.functionField q, ?_⟩ q
  rintro V ⟨U, hU, hne, B, φ, hφ, hdom, rfl⟩ p
  let : Algebra Γ(X, U) B := φ.hom.toAlgebra
  have : Algebra.Etale Γ(X, U) B := hφ
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  let := Curve.genericField (A := Γ(X, U)) (B := B) (K := X.functionField)
  exact ext_subsingleton_of_iso _ (chartFibreObjIso hU φ hφ) _ _
    (GaloisCech.ext_Gm_subsingleton_of_finite_ratFunc k X.functionField
      (X.functionField ⊗[Γ(X, U)] B) p)

end WeilConjectures.Etale


