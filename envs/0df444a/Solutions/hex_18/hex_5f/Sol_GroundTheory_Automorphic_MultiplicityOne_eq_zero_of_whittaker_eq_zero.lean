-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.eq_zero_of_whittaker_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T23:25:45.66961+00:00
-- url     : https://prove2.me/submissions/e9194ab5-8ced-4d39-bcf5-0cd790d83521

import Mathlib
import Definitions.hex_c6.hex_18.Def_GroundTheory_AutomorphicForms_FourierWhittaker
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Theorems.hex_19.hex_97.Thm_GroundTheory_Automorphic_MultiplicityOne_partialCoeff_succ_eq_zero
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_96.hex_89.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_self
import Theorems.hex_62.hex_be.Thm_GroundTheory_Automorphic_FourierWhittaker_whittaker_eq_partialCoeff
import Theorems.hex_6d.hex_e6.Thm_GroundTheory_Automorphic_FourierWhittaker_whittaker_eq_partialCoeff_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open AutomorphicForm FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hc : Continuous ϕ)
    (hl : IsLeftInvariant ϕ) (hcusp : IsCuspidal ϕ)
    (hV : ∃ V : OpenSubgroup (AdelicGLn.FiniteAdelicGL K n),
      ∀ g, ∀ v ∈ V, ϕ (g * finEmb K n v) = ϕ g)
    (hW : ∀ g, whittaker ϕ g = 0) : ϕ = 0 := by
  obtain ⟨V, hV⟩ := hV
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    funext g
    rw [← partialCoeff_self ϕ, ← whittaker_eq_partialCoeff_zero hc g]
    exact hW g
  · have key : ∀ k, 0 < k → k ≤ n → ∀ g, partialCoeff ϕ k g = 0 := by
      intro k
      induction k with
      | zero => intro h; exact absurd h (lt_irrefl 0)
      | succ m ih =>
        intro _ hm g
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [← whittaker_eq_partialCoeff hc hn g]
          exact hW g
        · exact partialCoeff_succ_eq_zero hc hl hcusp hV hm0 (by omega) (ih hm0 (by omega)) g
    funext g
    rw [← partialCoeff_self ϕ]
    exact key n hn le_rfl g
end GroundTheory.Automorphic.MultiplicityOne
