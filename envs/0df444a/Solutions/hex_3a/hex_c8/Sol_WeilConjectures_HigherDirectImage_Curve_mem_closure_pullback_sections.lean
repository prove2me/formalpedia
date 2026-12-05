-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.mem_closure_pullback_sections
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:26:20.412471+00:00
-- url     : https://prove2.me/submissions/56561c64-cc5a-4b56-a774-cc2d037aa16d

import Mathlib
import Definitions.hex_5f.hex_85.Def_WeilConjectures_HigherDirectImage_CurveSecBC
import Theorems.hex_d4.hex_8c.Thm_AlgebraicGeometry_Scheme_Pullback_isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.mem_closure_pullback_sections`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing TensorProduct

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

/-- Sections of a fibre product of affine opens -/
theorem _root_.solution {R : Type} [CommRing R] {X Y P : Scheme.{0}}
    {fX : X ⟶ Spec (.of R)} {fY : Y ⟶ Spec (.of R)} {p₁ : P ⟶ X} {p₂ : P ⟶ Y}
    (hP : IsPullback p₁ p₂ fX fY) {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : IsAffineOpen V) :
    IsAffineOpen (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V) ∧ ∀ s : Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V),
      s ∈ AddSubmonoid.closure {x | ∃ a b, x = p₁.appLE U _ inf_le_left a *
        p₂.appLE V _ inf_le_right b} := by
  set ι := hP.isoPullback
  set W := pullback.fst fX fY ⁻¹ᵁ U ⊓ pullback.snd fX fY ⁻¹ᵁ V
  set W' := p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom fX U
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom fY V
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom (pullback.fst fX fY ≫ fX) W
  obtain ⟨hW, e, he⟩ :=
    Scheme.Pullback.isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
      fX fY U hU V hV
  have hle : W' ≤ ι.hom ⁻¹ᵁ W := fun x hx ↦ by
    refine ⟨?_, ?_⟩
    · change (ι.hom ≫ pullback.fst fX fY) x ∈ U
      rw [hP.isoPullback_hom_fst]
      exact hx.1
    · change (ι.hom ≫ pullback.snd fX fY) x ∈ V
      rw [hP.isoPullback_hom_snd]
      exact hx.2
  have hle' : W ≤ ι.inv ⁻¹ᵁ W' := fun x hx ↦ by
    refine ⟨?_, ?_⟩
    · change (ι.inv ≫ p₁) x ∈ U
      rw [hP.isoPullback_inv_fst]
      exact hx.1
    · change (ι.inv ≫ p₂) x ∈ V
      rw [hP.isoPullback_inv_snd]
      exact hx.2
  have hle'' : ι.hom ⁻¹ᵁ W ≤ W' := fun x hx ↦ by
    refine ⟨?_, ?_⟩
    · change p₁ x ∈ U
      rw [← hP.isoPullback_hom_fst]
      exact hx.1
    · change p₂ x ∈ V
      rw [← hP.isoPullback_hom_snd]
      exact hx.2
  have hW' : IsAffineOpen W' := le_antisymm hle'' hle ▸ hW.preimage ι.hom
  refine ⟨hW', fun s ↦ ?_⟩
  set F := ι.hom.appLE W W' hle
  have hFG : F (ι.inv.appLE W' W hle' s) = s := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    exact appLE_self_eq_of_eq_id _ ι.hom_inv_id _ _ s
  have key : ∀ z, F (e z) ∈ AddSubmonoid.closure
      {x | ∃ a b, x = p₁.appLE U _ inf_le_left a * p₂.appLE V _ inf_le_right b} := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | tmul a b =>
      refine AddSubmonoid.subset_closure ⟨a, b, ?_⟩
      rw [he, map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
        Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
        appLE_congr_apply hP.isoPullback_hom_fst, appLE_congr_apply hP.isoPullback_hom_snd]
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  rw [← hFG, ← e.apply_symm_apply (ι.inv.appLE W' W hle' s)]
  exact key _

section BC

variable {R : Type}
  [CommRing R]
  {X : Scheme.{0}}
  {c : X ⟶ Spec (.of R)}
  {L : Type}
  [Field L]
  {ρ : Spec (.of L) ⟶ Spec (.of R)}
  {Y : Scheme.{0}}
  {g : Y ⟶ X}
  {cY : Y ⟶ Spec (.of L)}

variable (hP : IsPullback g cY c ρ)

end BC

end WeilConjectures.HigherDirectImage.Curve
end

end
