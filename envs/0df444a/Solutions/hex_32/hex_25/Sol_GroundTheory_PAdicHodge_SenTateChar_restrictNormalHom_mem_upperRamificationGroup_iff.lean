-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.restrictNormalHom_mem_upperRamificationGroup_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:20:41.823724+00:00
-- url     : https://prove2.me/submissions/ba89a00d-e8b9-401b-995a-30c59063cb80

import Mathlib
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_40.hex_4b.Def_GroundTheory_PAdicHodge_SenTateCharUnits
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Theorems.hex_dd.hex_9d.Thm_GroundTheory_PAdicHodge_SenTateChar_restrictNormalHom_charTower_eq_one_iff
import Theorems.hex_ec.hex_4e.Thm_GroundTheory_PAdicHodge_SenTateChar_restrictAb_restrictNormalHom
import Theorems.hex_47.hex_07.Thm_GroundTheory_LocalField_map_unitFiltrationUnits_restrictAb_localArtinMap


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
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {K} (η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ)
variable {η}
variable (η)
variable {η}
variable (K) [FiniteDimensional ℚ_[p] K]
variable {K}
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (hη : Continuous η) (k n : ℕ)
    [FiniteDimensional K (charTower η k)] [IsAbelianGalois K (charTower η k)]
    (σ : Gal(PadicAlgCl p/K)) :
    AlgEquiv.restrictNormalHom (charTower η k) σ ∈ upperRamificationGroup K (charTower η k) n ↔
      η σ ∈ artinImage K η n ⊔ unitsOneAdd p k := by
  set M := charTower η k
  set Lab := maximalAbelianExtension K (PadicAlgCl p)
  have hM := le_maximalAbelianExtension M
  rw [← map_unitFiltrationUnits_restrictAb_localArtinMap M n, Subgroup.mem_sup]
  constructor
  · rintro ⟨u, hu, huσ⟩
    obtain ⟨ρ, hρ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := Lab)
      (E := PadicAlgCl p) (localArtinMap K (PadicAlgCl p) u)
    have hρA : ρ ∈ artinGal K n := ⟨u, hu, hρ.symm⟩
    refine ⟨η ρ, ⟨ρ, hρA, rfl⟩, η (ρ⁻¹ * σ), ?_, by rw [map_mul, map_inv, mul_inv_cancel_left]⟩
    have h1 : AlgEquiv.restrictNormalHom M (ρ⁻¹ * σ) = 1 := by
      rw [map_mul, map_inv, ← huσ, MonoidHom.comp_apply, ← hρ, restrictAb_restrictNormalHom,
        inv_mul_cancel]
    exact (restrictNormalHom_charTower_eq_one_iff hη k _).1 h1
  · rintro ⟨a, ⟨ρ, hρA, rfl⟩, b, hb, hab⟩
    obtain ⟨u, hu, hu'⟩ := hρA
    refine ⟨u, hu, ?_⟩
    have h1 : AlgEquiv.restrictNormalHom M (ρ⁻¹ * σ) = 1 := by
      refine (restrictNormalHom_charTower_eq_one_iff hη k _).2 ?_
      rw [map_mul, map_inv, ← hab, inv_mul_cancel_left]
      exact hb
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    rw [MonoidHom.comp_apply, hu', restrictAb_restrictNormalHom, h1]
end GroundTheory.PAdicHodge.SenTateChar
