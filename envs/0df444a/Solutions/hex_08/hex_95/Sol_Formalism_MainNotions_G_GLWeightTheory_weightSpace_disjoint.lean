-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.weightSpace_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:26:40.875933+00:00
-- url     : https://prove2.me/submissions/36f81ac0-7d61-443a-9a95-c95cc9b2eeb5

import Definitions.hex_b3.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorFixedMem
import Definitions.hex_3e.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsotypicStableUnderOperators
import Definitions.hex_f9.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LagrangeProjectorPreservesStable
import Theorems.hex_4e.hex_1a.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSpace_iff_diagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution [CharZero K] (E : GLOps n K V) {mu ka : Fin n → ℤ} (h : mu ≠ ka) {x : V}
    (h1 : x ∈ weightSp E mu) (h2 : x ∈ weightSp E ka) : x = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  have e1 := (mem_weightSpace_iff_diagonal E mu x).1 h1 a
  have e2 := (mem_weightSpace_iff_diagonal E ka x).1 h2 a
  rw [e1] at e2
  have e3 : ((mu a : K) - (ka a : K)) • x = 0 := by rw [sub_smul, e2, sub_self]
  rcases smul_eq_zero.1 e3 with h0 | h0
  · exact absurd (by exact_mod_cast sub_eq_zero.1 h0) ha
  · exact h0
end Formalism.MainNotions.G.GLWeightTheory
