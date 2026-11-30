-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BmuAdapt.exists_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:18:00.751433+00:00
-- url     : https://prove2.me/submissions/15382845-f174-4eb0-a840-aed4f8f5e008

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_6e.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_AdaptExists
import Theorems.hex_b0.hex_d6.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_sub_left
import Theorems.hex_4e.hex_80.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_sub_right
import Theorems.hex_1a.hex_6c.Thm_GlobalTheory_CompanionTheory_BmuAdapt_star_herm
import Theorems.hex_4e.hex_ac.Thm_GlobalTheory_CompanionTheory_BmuAdapt_mem_UH_of_herm
import Theorems.hex_67.hex_8a.Thm_GlobalTheory_CompanionTheory_BmuAdapt_refl_iso
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_a9.hex_eb.Thm_CompanionTheory_D_gk_admitted_CholeskyDecomposition_Adapted_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants CompanionTheory.D.Upq.Sm CompanionTheory.Bmu
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BmuAdapt
variable {ι : Type*} [Fintype ι]
variable [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.BmuAdapt
theorem _root_.solution {H : Matrix ι ι ℂ} (hH : Hᴴ = H) (u z : ι → ℂ) (huz : herm H u u = herm H z z)
    (hc : herm H u u - herm H u z ≠ 0) :
    ∃ γ : Matrix ι ι ℂ, γᴴ * H * γ = H ∧ γ *ᵥ u = z ∧
      ∀ x, herm H x u = 0 → herm H x z = 0 → γ *ᵥ x = x := by
  set v := u - z with hv
  set c := herm H u v with hcdef
  have hc0 : c ≠ 0 := by rwa [hcdef, hv, herm_sub_right]
  have hsc0 : star c ≠ 0 := by simpa using hc0
  have hvv : herm H v v = c + star c := by
    rw [hcdef, star_herm hH, hv]
    simp only [herm_sub_left, herm_sub_right]
    rw [huz]; ring
  have act : ∀ x, (1 - c⁻¹ • vecMulVec v (star v ᵥ* H)) *ᵥ x = x - (c⁻¹ * herm H x v) • v := by
    intro x
    rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, ← dotProduct_mulVec]
    congr 1
    ext i
    simp [herm]
    ring
  refine ⟨1 - c⁻¹ • vecMulVec v (star v ᵥ* H), ?_, ?_, ?_⟩
  · apply mem_UH_of_herm
    intro x y
    rw [act, act]
    exact refl_iso hH v c hc0 hvv x y
  · rw [act, ← hcdef, inv_mul_cancel₀ hc0, one_smul, hv]; abel
  · intro x h1 h2
    rw [act, hv, herm_sub_right, h1, h2]; simp
end GlobalTheory.CompanionTheory.BmuAdapt
