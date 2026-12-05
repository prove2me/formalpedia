-- Prove2me | Definitions.hex_fb.hex_c9.Def_WeilConjectures_Etale_LocallyConstantStalk
-- name    : WeilConjectures_Etale_LocallyConstantStalk
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:40.045049+00:00
-- url     : https://prove2.me/theorems/fbc9043b-fa45-54c6-aa05-a8a42b165557
-- title:
--   The stalk of the sheaf of locally constant functions is the group of values
-- statement:
--   Let $E$ be an abelian group and $\sigma:\operatorname{Spec}\Omega\to W$ a geometric point with $\Omega$ separably closed.
--   - `fibPtOf σ v`: the point of an étale neighbourhood $V$ under $\sigma$ given by a lift $v$.
--   - `evLC E σ`: evaluation $(\mathcal{LC}_E)_\sigma\to E$ of a germ of a locally constant function at the image of $\sigma$; it is injective and surjective.
--   - `evLCEquiv E σ`: the resulting isomorphism $(\mathcal{LC}_E)_\sigma\cong E$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d1.hex_4d.Def_WeilConjectures_Etale_StalkwiseInjectivity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The stalk of the sheaf of locally constant functions is the group of values -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.Embed

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {W : Scheme.{u}} (E : Ab.{u + 1}) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (σ : Spec (.of Ω) ⟶ W)

/-- The point of an étale neighbourhood selected by a lift of the geometric point. -/
abbrev fibPtOf {V : W.Etale} (v : (Scheme.pointSmallEtale σ).fiber.obj V) : V.left :=
  v.left (default : Spec (.of Ω))

/-- Evaluation of germs of locally constant functions at a geometric point. -/
def evLC : (stk σ).obj (LocConstU.LC (X := W) E) ⟶ E :=
  (Scheme.pointSmallEtale σ).presheafFiberDesc (P := (LocConstU.LC (X := W) E).obj)
    (fun V v ↦ AddCommGrpCat.ofHom (LocallyConstant.evalAddMonoidHom (fibPtOf σ v)))
    (fun V V' g v ↦ by
      ext f
      rfl)

lemma evLC_germ (V : W.Etale) (v : (Scheme.pointSmallEtale σ).fiber.obj V)
    (f : LocallyConstant V.left E) :
    evLC E σ ((Scheme.pointSmallEtale σ).toPresheafFiber V v (LocConstU.LC (X := W) E).obj f) =
      f (fibPtOf σ v) := by
  have := (Scheme.pointSmallEtale σ).toPresheafFiber_presheafFiberDesc
    (P := (LocConstU.LC (X := W) E).obj)
    (fun V v ↦ AddCommGrpCat.ofHom (LocallyConstant.evalAddMonoidHom (fibPtOf σ v)))
    (fun V V' g v ↦ by ext f; rfl) V v
  exact ConcreteCategory.congr_hom this f

lemma germ_eq_zero_of_apply_eq_zero (V : W.Etale) (v : (Scheme.pointSmallEtale σ).fiber.obj V)
    (f : LocallyConstant V.left E) (hf : f (fibPtOf σ v) = 0) :
    (Scheme.pointSmallEtale σ).toPresheafFiber V v (LocConstU.LC (X := W) E).obj f = 0 := by
  let O : V.left.Opens := ⟨f ⁻¹' {0}, f.isLocallyConstant.isOpen_fiber 0⟩
  have hrange : Set.range v.left ⊆ (O : Set V.left) := by
    rintro _ ⟨a, rfl⟩
    change Spec (.of Ω) at a
    have ha : a = default := Subsingleton.elim _ _
    subst ha
    exact hf
  let l : Spec (.of Ω) ⟶ O.toScheme := IsOpenImmersion.lift O.ι v.left (by
    rw [Scheme.Opens.range_ι]
    exact hrange)
  have hl : l ≫ O.ι = v.left := IsOpenImmersion.lift_fac _ _ _
  let v' : (Scheme.pointSmallEtale σ).fiber.obj (LocConstU.openObj O) :=
    Over.homMk l (by
      change l ≫ O.ι ≫ V.hom = σ
      rw [← Category.assoc, hl]
      exact Over.w v)
  have hv' : (Scheme.pointSmallEtale σ).fiber.map (LocConstU.openHom O) v' = v := by
    apply Over.OverMorphism.ext
    exact hl
  rw [← hv', ← GrothendieckTopology.Point.toPresheafFiber_w_apply]
  have h0 : (LocConstU.LC (X := W) E).obj.map (LocConstU.openHom O).op f = 0 := by
    apply LocallyConstant.ext
    intro y
    exact y.2
  rw [h0, map_zero]

theorem evLC_injective : Function.Injective (evLC E σ) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨V, v, f, rfl⟩ := (Scheme.pointSmallEtale σ).toPresheafFiber_jointly_surjective z
  erw [evLC_germ] at hz
  exact germ_eq_zero_of_apply_eq_zero E σ V v f hz

theorem evLC_surjective : Function.Surjective (evLC E σ) := by
  intro e
  refine ⟨(Scheme.pointSmallEtale σ).toPresheafFiber (topEtale W) (topPt (s := σ))
    (LocConstU.LC (X := W) E).obj (LocallyConstant.const _ e), ?_⟩
  rw [evLC_germ]
  rfl

/-- The stalk of the sheaf of locally constant `E`-valued functions is `E`. -/
def evLCEquiv : ToType ((stk σ).obj (LocConstU.LC (X := W) E)) ≃+ ToType E :=
  AddEquiv.ofBijective (evLC E σ).hom ⟨evLC_injective E σ, evLC_surjective E σ⟩

end WeilConjectures.Etale.Embed


