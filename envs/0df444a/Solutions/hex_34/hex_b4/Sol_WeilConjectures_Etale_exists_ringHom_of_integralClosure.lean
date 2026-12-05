-- Prove2me | solution 1 for WeilConjectures.Etale.exists_ringHom_of_integralClosure
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:02.126678+00:00
-- url     : https://prove2.me/submissions/28b9385b-9126-4edd-9aac-e57a7d646c14

import Mathlib
import Theorems.hex_cf.hex_bd.Thm_WeilConjectures_Etale_integralClosureLocalizationMap_coe
import Theorems.hex_d9.hex_2d.Thm_WeilConjectures_Etale_isLocalization_integralClosure_localization
import Theorems.hex_4e.hex_09.Thm_WeilConjectures_Etale_tensor_finite_etale_localization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_ringHom_of_integralClosure`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors

namespace WeilConjectures.Etale

/-- Maps out of the normalization extend to the generic algebra -/
theorem _root_.solution (H B₂ BF E : Type) [CommRing H] [CommRing B₂]
    [CommRing BF] [CommRing E] [Algebra H B₂] [Algebra H BF] [Algebra BF E] [Algebra H E]
    [IsScalarTower H BF E] [Module.Finite BF E] [Algebra.Etale BF E] (S : Submonoid H)
    [IsLocalization S BF] (T : Type) [CommRing T]
    (κ : integralClosure B₂ (B₂ ⊗[H] E) →+* T)
    (hκ : ∀ s ∈ S, IsUnit (κ (algebraMap B₂ _ (algebraMap H B₂ s)))) :
    ∃ χ : E →+* T, ∀ h : H, χ (algebraMap H E h) = κ (algebraMap B₂ _ (algebraMap H B₂ h)) := by
  classical
  obtain ⟨_, _, hfin, -, hloc⟩ := tensor_finite_etale_localization H B₂ BF E S
  set Y := B₂ ⊗[H] E
  set Rₘ := B₂ ⊗[H] BF
  set M := Algebra.algebraMapSubmonoid B₂ S
  have hHY : ∀ h : H, algebraMap B₂ Y (algebraMap H B₂ h) =
      Algebra.TensorProduct.includeRight (R := H) (A := B₂) (B := E) (algebraMap H E h) := by
    intro h
    change algebraMap H B₂ h ⊗ₜ[H] (1 : E) = (1 : B₂) ⊗ₜ[H] algebraMap H E h
    rw [Algebra.algebraMap_eq_smul_one (A := B₂), Algebra.algebraMap_eq_smul_one (A := E),
      TensorProduct.smul_tmul]
  haveI : IsLocalization (Algebra.algebraMapSubmonoid Y M) Y := IsLocalization.self (by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rw [IsUnit.mem_submonoid_iff, hHY, IsScalarTower.algebraMap_apply H BF E]
    exact ((IsLocalization.map_units BF ⟨s, hs⟩).map (algebraMap BF E)).map _)
  haveI := hfin
  haveI : Algebra.IsIntegral Rₘ Y := Algebra.IsIntegral.of_finite Rₘ Y
  letI := (integralClosureLocalizationMap_ofLocalization (R := B₂) (Y := Y) (Rₘ := Rₘ) (Yₘ := Y)).toAlgebra
  haveI := isLocalization_integralClosure_localization (R := B₂) (Y := Y) (Rₘ := Rₘ) (Yₘ := Y) M
  let χ₀ : integralClosure Rₘ Y →+* T :=
    IsLocalization.lift (M := Algebra.algebraMapSubmonoid (integralClosure B₂ Y) M) (g := κ)
      (fun ⟨y, hy⟩ ↦ by
        obtain ⟨m, ⟨s, hs, rfl⟩, rfl⟩ := hy
        exact hκ s hs)
  let ι : E →+* integralClosure Rₘ Y :=
    (Algebra.TensorProduct.includeRight (R := H) (A := B₂) (B := E)).toRingHom.codRestrict
      (integralClosure Rₘ Y).toSubring fun x ↦ Algebra.IsIntegral.isIntegral _
  refine ⟨χ₀.comp ι, fun h ↦ ?_⟩
  have hι : ι (algebraMap H E h) = algebraMap (integralClosure B₂ Y) (integralClosure Rₘ Y)
      (algebraMap B₂ _ (algebraMap H B₂ h)) := by
    apply Subtype.ext
    change Algebra.TensorProduct.includeRight (algebraMap H E h) =
      ((integralClosureLocalizationMap_ofLocalization (R := B₂) (Y := Y) (Rₘ := Rₘ) (Yₘ := Y)
        (algebraMap B₂ _ (algebraMap H B₂ h)) : integralClosure Rₘ Y) : Y)
    rw [integralClosureLocalizationMap_coe, ← hHY]
    rfl
  rw [RingHom.comp_apply, hι, IsLocalization.lift_eq]

end WeilConjectures.Etale
end

end
