-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.Model.IsGalIso.galois_iso_isHomeomorph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:57:42.744125+00:00
-- url     : https://prove2.me/submissions/266c0b75-765d-46d4-92e7-8ca19ec131c0

import Mathlib
import Definitions.hex_cf.hex_3d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBA
import Definitions.hex_66.hex_15.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBB
import Theorems.hex_be.hex_79.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_continuous_gal_of_fix
import Theorems.hex_fe.hex_0e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Model_IsGalIso_symm_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ValuativeRel Function
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] {p : ℕ} [Fact p.Prime] (m : Model K p)
variable {m}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
namespace Model.IsGalIso
theorem _root_.solution {φ} (hφ : m.IsGalIso φ) : IsHomeomorph φ := by
  have hint : Algebra.IsIntegral m.K' (PadicAlgCl p) := Algebra.IsIntegral.tower_top (R := ℚ_[p])
  have h1 : Continuous φ.toMonoidHom := continuous_gal_of_fix φ.toMonoidHom fun y => ⟨m.E.symm y, fun σ hσ => by
    show φ σ y = y
    have := hφ σ (m.E.symm y)
    rwa [hσ, RingEquiv.apply_symm_apply] at this⟩
  have h2 : Continuous φ.symm.toMonoidHom := continuous_gal_of_fix φ.symm.toMonoidHom fun y => ⟨m.E y, fun τ hτ => by
    show φ.symm τ y = y
    apply m.E.injective
    rw [hφ.symm_apply, hτ]⟩
  exact (Homeomorph.mk φ.toEquiv h1 h2).isHomeomorph
end Model.IsGalIso
end ReciprocityTheory.DiscreteGroups.LocalClassField
