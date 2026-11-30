-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.level_from_reps_hyp_lift_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:47:52.42117+00:00
-- url     : https://prove2.me/submissions/48ef6712-58cf-4f1a-8d01-7b40c475f139

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_8b.hex_ad.Thm_Formalism_MainNotions_S_Inh_hyp_transport_along_level_eq
import Theorems.hex_76.hex_9e.Thm_Formalism_MainNotions_S_Inh_level_from_reps_hyp
import Theorems.hex_b4.hex_6c.Thm_Formalism_MainNotions_S_Inh_level_from_reps_lift_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
variable (k0 r : ℕ) (Hp Hq : Type) [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [FiniteDimensional ℂ Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℂ Hq] [FiniteDimensional ℂ Hq]
    (σ : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hp →L[ℂ] Hp))
    (σ' : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hq →L[ℂ] Hq))
variable (u u' : Fin (k0 + 1) → ℝ) (I : Set ℝ)
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (hσ : Formalism.MainNotions.S.IsHCTypeU (k0 + 1) u σ) (hσ' : Formalism.MainNotions.S.IsHCTypeU (k0 + 1) u' σ')
    (hint : ∀ i, ∃ m : ℤ, u i - u' i = m) (hI : Formalism.MainNotions.S.IsCutS u u' I)
    (hρ : ∃ ρ : Fin k0 → ℝ, Interlace u ρ ∧ Interlace u' ρ) :
    HypC ((levelFromCompactRepresentations k0 r Hp Hq σ σ').up (fun g => σ (upperBlockOfMatrix k0 (r + 1) g)) (fun g => σ' (upperBlockOfMatrix k0 (r + 1) g))) u u' I := by
  obtain ⟨_, H''⟩ := hyp_transport_along_level_eq k0 (r + 1) Hp Hq σ σ' _ (level_from_reps_lift_rank k0 r Hp Hq σ σ') u u' I
    (level_from_reps_hyp k0 (r + 1) Hp Hq σ σ' u u' I hσ hσ' hint hI hρ)
  exact H''
end Formalism.MainNotions.S.Inh
