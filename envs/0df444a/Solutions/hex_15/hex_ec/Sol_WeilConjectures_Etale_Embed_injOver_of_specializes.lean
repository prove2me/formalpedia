-- Prove2me | solution 1 for WeilConjectures.Etale.Embed.injOver_of_specializes
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:43.621039+00:00
-- url     : https://prove2.me/submissions/71f8ccf6-4321-4e3c-a5ed-b4c43eab4c66

import Mathlib
import Definitions.hex_d3.hex_41.Def_WeilConjectures_Etale_StalkInjectivitySpread

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Embed.injOver_of_specializes`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.Embed

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {W : Scheme.{u}}

/-- Injectivity on stalks propagates along specializations for a locally constant source -/
theorem _root_.solution {E : Ab.{u + 1}} {G' H' : SmallEtaleAbelianSheaf W}
    (ε : G' ≅ LocConstU.LC (X := W) E) (φ : G' ⟶ H') {w₁ w₂ : W} (h12 : w₁ ⤳ w₂)
    (h : InjOver φ w₁) : InjOver φ w₂ := by
  intro Ω _ _ σ hσ
  rw [AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨V, v, k, rfl⟩ := (Scheme.pointSmallEtale σ).toPresheafFiber_jointly_surjective z
  erw [stk_map_germ] at hz
  have hz' : (Scheme.pointSmallEtale σ).toPresheafFiber V v H'.obj (φ.hom.app (op V) k) =
      (Scheme.pointSmallEtale σ).toPresheafFiber V v H'.obj 0 := by
    rw [hz, map_zero]
  obtain ⟨Y, f, y, hy, hk⟩ :=
    ((Scheme.pointSmallEtale σ).toPresheafFiber_eq_iff' _ _ _ _).1 hz'
  let k₁ : ToType (G'.obj.obj (op Y)) := G'.obj.map f.op k
  have hk₁ : φ.hom.app (op Y) k₁ = 0 := by
    have := ConcreteCategory.congr_hom (φ.hom.naturality f.op) k
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at this
    change φ.hom.app (op Y) (G'.obj.map f.op k) = 0
    rw [this, hk, map_zero]

  let p : Y.left := fibPtOf σ y
  have hp : Y.hom p = w₂ := by
    rw [← hσ]
    exact congrArg (fun g : Spec (.of Ω) ⟶ W ↦ g (default : Spec (.of Ω))) (Over.w y)
  obtain ⟨p', hp'p, hYp'⟩ := Flat.generalizingMap Y.hom (hp ▸ h12)
  let σ' : Spec (.of (SeparableClosure (Y.left.residueField p'))) ⟶ W := geomPt Y.left p' ≫ Y.hom
  have hσ' : σ' default = w₁ := by
    change Y.hom (geomPt Y.left p' default) = w₁
    rw [geomPt_default, hYp']
  let y' : (Scheme.pointSmallEtale σ').fiber.obj Y := Over.homMk (geomPt Y.left p') rfl
  have hmono := h _ σ' hσ'
  rw [AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero] at hmono
  have hgerm' : (Scheme.pointSmallEtale σ').toPresheafFiber Y y' G'.obj k₁ = 0 := by
    apply hmono
    erw [stk_map_germ, hk₁, map_zero]

  let F : LocallyConstant Y.left E := ε.hom.hom.app (op Y) k₁
  have hFp' : F p' = 0 := by
    have h1 := evLC_germ E σ' Y y' F
    have h2 : (Scheme.pointSmallEtale σ').toPresheafFiber Y y' (LocConstU.LC (X := W) E).obj F =
        0 := by
      have := stk_map_germ σ' ε.hom Y y' k₁
      erw [hgerm', map_zero] at this
      exact this.symm
    erw [h2, map_zero] at h1
    have h3 : fibPtOf σ' y' = p' := geomPt_default Y.left p'
    rw [h3] at h1
    exact h1.symm
  have hFp : F p = 0 := by
    have hop : IsOpen (F ⁻¹' {F p}) := F.isLocallyConstant.isOpen_fiber _
    have : p' ∈ F ⁻¹' {F p} := hp'p.mem_open hop rfl
    rw [← hFp']
    exact this.symm
  have hgermF := germ_eq_zero_of_apply_eq_zero E σ Y y F hFp
  have hgerm : (Scheme.pointSmallEtale σ).toPresheafFiber Y y G'.obj k₁ = 0 := by
    have hinj : Function.Injective ((stk σ).map ε.hom) :=
      (AddCommGrpCat.mono_iff_injective _).1 inferInstance
    apply hinj
    erw [stk_map_germ, map_zero]
    exact hgermF
  rw [← hy]
  erw [← GrothendieckTopology.Point.toPresheafFiber_w_apply]
  exact hgerm

end WeilConjectures.Etale.Embed
end

end
