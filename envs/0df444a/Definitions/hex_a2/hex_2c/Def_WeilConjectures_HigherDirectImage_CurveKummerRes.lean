-- Prove2me | Definitions.hex_a2.hex_2c.Def_WeilConjectures_HigherDirectImage_CurveKummerRes
-- name    : WeilConjectures_HigherDirectImage_CurveKummerRes
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:20.069748+00:00
-- url     : https://prove2.me/theorems/a22c1e27-5c69-549a-a6c8-0ac05c735dad
-- title:
--   Kummer boundary and restriction
-- statement:
--   For $g:Y\to X$ and $n$ invertible on $X$, restriction commutes with the Kummer boundary $H^1(\mathbb G_m)\to H^2(\mu_n)$, after identifying the coefficients.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 28.1 (tag 03PL), Kummer sequence, p. 31. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Kummer boundary and restriction -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (g : Y ⟶ X) (n : ℕ) [NeZero n] (hX : IsUnit (n : Γ(X, ⊤)))
  (hY : IsUnit (n : Γ(Y, ⊤)))

omit [NeZero n] in
lemma ext_comp_comm_aux {C : Type*} [Category C] [Abelian C] [HasExt C] {P B B' D E : C}
    (a : Ext P B 1) (e : Ext B D 1) (m : D ⟶ B') (m' : B ⟶ E) (e' : Ext E B' 1)
    (h : e.comp (Ext.mk₀ m) (add_zero 1) = (Ext.mk₀ m').comp e' (zero_add 1)) :
    (a.comp e (rfl : 1 + 1 = 2)).comp (Ext.mk₀ m) (add_zero 2) =
      (a.comp (Ext.mk₀ m') (add_zero 1)).comp e' rfl := by
  rw [Ext.comp_assoc_of_third_deg_zero, h, ← Ext.comp_assoc_of_second_deg_zero]

theorem res_kummer (δ : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) (Gm X) 1) :
    (res g (mu X n) 2 (δ.comp (Kummer.shortExact (X := X) n hX).extClass rfl)).comp
        (Ext.mk₀ (flat g (betaMu g n))) (add_zero 2) =
      ((res g (Gm X) 1 δ).comp (Ext.mk₀ (flat g (betaGm g))) (add_zero 1)).comp
        (Kummer.shortExact (X := Y) n hY).extClass rfl := by
  have hnat := ((Kummer.shortExact (X := X) n hX).map_of_exact (smallEtalePullback g)).extClass_naturality
    (Kummer.shortExact (X := Y) n hY) (flatMap g (S := Kummer.shortComplex X n)
      (S' := Kummer.shortComplex Y n) (betaMu g n) (betaGm g) (betaGm g)
      (betaMu_ι g n).symm (betaGm_nsmul g n))
  simp only [flatMap_τ₁, flatMap_τ₃] at hnat
  have hr := Gabber.res_comp_extClass (smallEtalePullback g) (tau g)
    (Kummer.shortExact (X := X) n hX) 1 δ
  erw [hr]
  exact ext_comp_comm_aux _ _ _ _ _ hnat

end WeilConjectures.HigherDirectImage.Curve


