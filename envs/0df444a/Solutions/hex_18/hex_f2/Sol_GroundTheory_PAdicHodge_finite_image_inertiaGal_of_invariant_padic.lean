-- Prove2me | solution 1 for GroundTheory.PAdicHodge.finite_image_inertiaGal_of_invariant_padic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:39:06.128851+00:00
-- url     : https://prove2.me/submissions/0683c74e-6ba3-4e70-b28b-68ba0cbfa8a6

import Mathlib
import Definitions.hex_ad.hex_a5.Def_GroundTheory_PAdicHodge_SenTateCharTrace
import Definitions.hex_52.hex_95.Def_GroundTheory_PAdicHodge_SenTateCharQp
import Definitions.hex_91.hex_fc.Def_GroundTheory_PAdicHodge_SenTateCharacters
import Theorems.hex_da.hex_36.Thm_GroundTheory_PAdicHodge_SenTateChar_eq_zero_of_mem_inertiaGal
import Theorems.hex_0d.hex_a9.Thm_GroundTheory_PAdicHodge_SenTateChar_exists_continuous_units_padicInt_lift
import Theorems.hex_25.hex_33.Thm_GroundTheory_PAdicHodge_SenTateChar_exists_mem_inertiaGal_unitsOneAdd_two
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
open CyclNorms GroundTheory.LocalField ValuativeRel SenTateChar
variable {p : ℕ} [hp : Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
theorem solution (η : Gal(PadicAlgCl p/K) →* ℚ_[p]ˣ)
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
