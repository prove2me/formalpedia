-- Prove2me | solution 1 for GroundTheory.LocalField.herbrandPhi_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:31:09.980977+00:00
-- url     : https://prove2.me/submissions/a56c5791-2203-47ba-a258-5af3f41181c6

import Mathlib
import Definitions.hex_da.hex_e7.Def_GroundTheory_LocalFields_HerbrandFunction
import Definitions.hex_53.hex_48.Def_GroundTheory_LocalFields_LowerIndexQuotient
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Theorems.hex_15.hex_23.Thm_GroundTheory_LocalField_sum_filter_restrictNormalHom_eq
import Theorems.hex_91.hex_eb.Thm_GroundTheory_LocalField_sum_enatMin_lowerIndex_coset
import Theorems.hex_ab.hex_87.Thm_GroundTheory_LocalField_card_lowerRamificationGroup_zero
import Theorems.hex_ef.hex_f3.Thm_GroundTheory_LocalField_herbrandPhi_eq_sum_lowerIndex
import Theorems.hex_7c.hex_99.Thm_GroundTheory_LocalField_ramificationIndex_pos
import Theorems.hex_2e.hex_9f.Thm_GroundTheory_LocalField_ramificationIndex_tower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L] (M : IntermediateField K L) [IsGalois K M]
namespace GroundTheory.LocalField
theorem _root_.solution (u : ℝ) :
    herbrandPhi K M (herbrandPhi M L u) = herbrandPhi K L u := by
  classical
  by_cases hu : -1 ≤ u
  · have hv : -1 ≤ herbrandPhi M L u := by
      rw [← herbrandPhi_of_nonpos (K := M) (L := L) (show (-1 : ℝ) ≤ 0 by norm_num)]
      exact (herbrandPhi_strictMono (K := M) (L := L)).monotone hu
    rw [herbrandPhi_eq_sum_lowerIndex (K := K) (L := M) hv,
      herbrandPhi_eq_sum_lowerIndex (K := K) (L := L) hu]
    have hfib : ∑ σ : L ≃ₐ[K] L, enatMin (lowerIndex K L σ) (u + 1) =
        ∑ s : M ≃ₐ[K] M, (ramificationIndex M L : ℝ) *
          enatMin (lowerIndex K M s) (herbrandPhi M L u + 1) := by
      rw [← Finset.sum_fiberwise Finset.univ (fun σ ↦ AlgEquiv.restrictNormalHom M σ)
        (fun σ ↦ enatMin (lowerIndex K L σ) (u + 1))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := M) L s
      rw [sum_filter_restrictNormalHom_eq M (fun ρ ↦ enatMin (lowerIndex K L ρ) (u + 1)) σ,
        sum_enatMin_lowerIndex_coset M σ hu]
    rw [hfib, ← Finset.mul_sum, card_lowerRamificationGroup_zero K L,
      card_lowerRamificationGroup_zero K M, ramificationIndex_tower K M L]
    have h1 : (0 : ℝ) < ramificationIndex K M := by exact_mod_cast ramificationIndex_pos K M
    have h2 : (0 : ℝ) < ramificationIndex M L := by exact_mod_cast ramificationIndex_pos M L
    push_cast
    field_simp
  · have hu0 : u ≤ 0 := by linarith [not_le.mp hu]
    rw [herbrandPhi_of_nonpos (K := M) (L := L) hu0, herbrandPhi_of_nonpos hu0,
      herbrandPhi_of_nonpos hu0]
end GroundTheory.LocalField
