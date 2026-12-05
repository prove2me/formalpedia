-- Prove2me | Definitions.hex_00.hex_9f.Def_WeilConjectures_PoincareDuality_TraceFKKummerClassLevels
-- name    : WeilConjectures_PoincareDuality_TraceFKKummerClassLevels
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:02.050322+00:00
-- url     : https://prove2.me/theorems/009f2b5b-9fce-586b-9d62-0a9d500df2a6
-- title:
--   Levels of the Kummer class
-- statement:
--   `level ℓ ν` $=\ell^{\nu+1}$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f3.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKKummerLevelInclusion
import Definitions.hex_12.hex_e1.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Levels of the Kummer class -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Curve


namespace WeilConjectures.PoincareDuality.TraceFK

private theorem comp_mk₀_nsmul_id {C : Type*} [Category C] [Abelian C] [HasExt C]
    {V W : C} (δ : Ext V W 1) (m : ℕ) :
    δ.comp (Ext.mk₀ (m • 𝟙 W)) (add_zero 1) = m • δ := by
  have he : Ext.mk₀ (m • 𝟙 W) = m • Ext.mk₀ (𝟙 W) :=
    map_nsmul (Ext.addEquiv₀.symm : (W ⟶ W) ≃+ Ext W W 0) _ _
  rw [he]
  exact (map_nsmul (δ.precomp W (add_zero 1)) _ _).trans
    (congrArg (m • ·) (Ext.comp_mk₀_id δ))

private theorem extClass_transition {C : Type*} [Category C] [Abelian C] [HasExt C]
    {S S' : ShortComplex C} (H : S.ShortExact) (H' : S'.ShortExact) (k : S ⟶ S')
    {V M M' : C} (E : M ≅ S.X₁) (E' : M' ≅ S'.X₁) (t : M ⟶ M')
    (hphi : E.hom ≫ k.τ₁ = t ≫ E'.hom)
    (δ : Ext V S.X₃ 1) (δ' : Ext V S'.X₃ 1) (m : ℕ)
    (hmul : δ.comp (Ext.mk₀ k.τ₃) (add_zero 1) = m • δ') :
    ((δ.comp H.extClass rfl).comp (Ext.mk₀ E.inv) (add_zero 2)).comp (Ext.mk₀ t) (add_zero 2) =
      m • ((δ'.comp H'.extClass rfl).comp (Ext.mk₀ E'.inv) (add_zero 2)) := by
  have hinv : E.inv ≫ t = k.τ₁ ≫ E'.inv := by
    apply (cancel_mono E'.hom).1
    simp only [Category.assoc, ← hphi, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hinv, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero δ,
    H.extClass_naturality H' k, ← Ext.comp_assoc_of_second_deg_zero, hmul]
  exact (congrArg (fun w : Ext V S'.X₁ 2 ↦ w.comp (Ext.mk₀ E'.inv) (add_zero 2))
    (map_nsmul (H'.extClass.postcomp V (rfl : 1 + 1 = 2)) m δ')).trans
      (map_nsmul ((Ext.mk₀ E'.inv).postcomp _ (add_zero 2)) _ _)

variable {X : Scheme.{0}} {R : Type} [CommRing R] (s : X ⟶ Spec (.of R))
  (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)

/-- The level `ℓ^{ν+1}`. -/
private abbrev level : ℕ := ℓ ^ (ν + 1)

end WeilConjectures.PoincareDuality.TraceFK


