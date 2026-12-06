-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.senTateCharacters
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:39:06.12629+00:00
-- url     : https://prove2.me/submissions/3ac64038-c713-4f8a-b903-db056548efea

import Mathlib
import Definitions.hex_fd.hex_c5.Def_GroundTheory_PAdicHodge_BCrisEigen
import Definitions.hex_91.hex_fc.Def_GroundTheory_PAdicHodge_SenTateCharacters
import Definitions.hex_ad.hex_71.Def_GroundTheory_PAdicHodge_BCrisRegularSenTate
import Theorems.hex_da.hex_36.Thm_GroundTheory_PAdicHodge_SenTateChar_eq_zero_of_mem_inertiaGal
import Theorems.hex_0d.hex_a9.Thm_GroundTheory_PAdicHodge_SenTateChar_exists_continuous_units_padicInt_lift
import Theorems.hex_25.hex_33.Thm_GroundTheory_PAdicHodge_SenTateChar_exists_mem_inertiaGal_unitsOneAdd_two
import Theorems.hex_02.hex_07.Thm_GroundTheory_PAdicHodge_mem_inertiaGal_of_forall_unramifiedClosure
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open CyclNorms GroundTheory.LocalField ValuativeRel SenTateChar
variable {p : ℕ} [hp : Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
theorem finite_image_inertiaGal_of_invariant (η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ)
    (hη : Continuous η)
    (hx : ∃ x : ℂ_[p], x ≠ 0 ∧ ∀ σ : Gal(PadicAlgCl p/K),
      algebraMap ℚ_[p] ℂ_[p] ((η σ : ℤ_[p]) : ℚ_[p]) * (σ • x) = x) :
    (η '' (inertiaGal K : Set Gal(PadicAlgCl p/K))).Finite := by
  by_contra hinf
  obtain ⟨τ, hτ, hτ2, hτ1⟩ := exists_mem_inertiaGal_unitsOneAdd_two K η hη hinf
  obtain ⟨x, hx0, hx⟩ := hx
  exact hx0 (eq_zero_of_mem_inertiaGal hη hτ hτ2 hτ1 hx)
end GroundTheory.PAdicHodge
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open CyclNorms GroundTheory.LocalField ValuativeRel SenTateChar
variable {p : ℕ} [hp : Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
theorem finite_image_inertiaGal_of_invariant_padic (η : Gal(PadicAlgCl p/K) →* ℚ_[p]ˣ)
    (hη : Continuous η)
    (hx : ∃ x : ℂ_[p], x ≠ 0 ∧ ∀ σ : Gal(PadicAlgCl p/K),
      algebraMap ℚ_[p] ℂ_[p] (η σ : ℚ_[p]) * (σ • x) = x) :
    (η '' (inertiaGal K : Set Gal(PadicAlgCl p/K))).Finite := by
  obtain ⟨η', hη', hηη'⟩ := exists_continuous_units_padicInt_lift η hη
  have h := finite_image_inertiaGal_of_invariant K η' hη' (by
    obtain ⟨x, hx0, hx⟩ := hx
    exact ⟨x, hx0, fun σ => by rw [hηη']; exact hx σ⟩)
  refine (h.image (Units.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toMonoidHom)).subset ?_
  rintro _ ⟨σ, hσ, rfl⟩
  refine ⟨η' σ, ⟨σ, hσ, rfl⟩, ?_⟩
  ext
  rw [Units.coe_map, ← hηη' σ]
  rfl
end GroundTheory.PAdicHodge
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Module
variable {p : ℕ} [hp : Fact p.Prime]
open GroundTheory.PAdicHodge.ACris
theorem solution : SenTateCharacters p := by
  intro K _ η hη x hx0 hx
  have hfin := finite_image_inertiaGal_of_invariant_padic K η⁻¹
    (show Continuous fun σ => (η σ)⁻¹ from hη.inv) ⟨x, hx0, fun σ => by
      rw [hx σ, ← mul_assoc, ← map_mul, MonoidHom.inv_apply, Units.inv_mul, map_one, one_mul]⟩
  refine (hfin.image (·⁻¹)).subset ?_
  rintro _ ⟨σ, hσ, rfl⟩
  exact ⟨η⁻¹ σ, ⟨σ, mem_inertiaGal_of_forall_unramifiedClosure hσ, rfl⟩, by simp⟩
