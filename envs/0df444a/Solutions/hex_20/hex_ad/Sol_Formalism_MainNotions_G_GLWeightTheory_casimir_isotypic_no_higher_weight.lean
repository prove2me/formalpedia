-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.casimir_isotypic_no_higher_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:53:06.462807+00:00
-- url     : https://prove2.me/submissions/bdec2b22-da8f-4440-9c53-a0ed134214d5

import Definitions.hex_4e.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicComponentLeLowerWeights
import Definitions.hex_a5.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrAevalStable
import Definitions.hex_a5.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirIsotypicNoHigherWeight
import Theorems.hex_1e.hex_bc.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_Pos_ht
import Theorems.hex_03.hex_41.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_WS_mem
import Theorems.hex_2a.hex_f4.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_WS_mono
import Theorems.hex_b7.hex_ed.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_c_lt
import Theorems.hex_6c.hex_1d.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_ht_add
import Theorems.hex_15.hex_82.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_isoIn_dom
import Theorems.hex_05.hex_ff.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_component_le_lower_weights


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution [CharZero K] [FiniteDimensional K V] (E : GLOps n K V) (hR : SatisfiesGLRelations E)
    (Wx : (Fin n → ℤ) → Submodule K V) (mu : Fin n → ℤ) (hmu : Dominant mu) (ν' : Fin n → ℤ)
    (hν' : ν' - mu ∈ cr_Pos n) (hpos : 0 < weightHeight' (ν' - mu)) (z : V)
    (hz : z ∈ ⨆ ν ∈ {ν : Fin n → ℤ | cr_c ν = cr_c mu}, isotypicPartIn E (Wx ν) ν) (hzw : z ∈ weightSp E ν') : z = 0 := by
  by_contra hne
  have hle : (⨆ ν ∈ {ν : Fin n → ℤ | cr_c ν = cr_c mu}, isotypicPartIn E (Wx ν) ν) ≤
      cr_WS E {τ | ∃ ν, Dominant ν ∧ cr_c ν = cr_c mu ∧ ν - τ ∈ cr_Pos n} := by
    refine iSup₂_le fun ν hν x hx => ?_
    by_cases hx0 : x = 0
    · rw [hx0]; exact zero_mem _
    · have hd := cr_isoIn_dom E hR (Wx ν) hx hx0
      have hsub : weightsBelow ν ⊆ {τ | ∃ ν, Dominant ν ∧ cr_c ν = cr_c mu ∧ ν - τ ∈ cr_Pos n} :=
        fun τ hτ => ⟨ν, hd, hν, hτ⟩
      exact cr_WS_mono E hsub (isotypic_component_le_lower_weights E hR (Wx ν) ν hx)
  obtain ⟨ν, hd, hc, hp⟩ := cr_WS_mem E (hle hz) hzw hne
  have e : ν - mu = (ν - ν') + (ν' - mu) := by abel
  have h1 : ν - mu ∈ cr_Pos n := by rw [e]; exact add_mem hp hν'
  have h2 : 0 < weightHeight' (ν - mu) := by
    rw [e, cr_ht_add]
    have := cr_Pos_ht hp
    omega
  have := cr_c_lt hd hmu h1 h2
  omega
end Formalism.MainNotions.G.GLWeightTheory
