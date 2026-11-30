-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.RatAlg.crt_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:07:24.12204+00:00
-- url     : https://prove2.me/submissions/5c43b102-02d2-46be-aa88-7eeee812df7c

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_b4.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalInputsFromLiterature

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.RatAlg
variable {R : Type*} [CommRing R]
namespace Formalism.MainNotions.UnusedSlot80.RatAlg
theorem _root_.solution {t P a U : R} (hc : Cop t P a) (hP : ∃ k : ℕ, ∃ β : R, t ^ k * U = P * β)
    (ha : ∃ k : ℕ, ∃ α : R, t ^ k * U = a * α) : ∃ k : ℕ, ∃ γ : R, t ^ k * U = (P * a) * γ := by
  obtain ⟨κ, x, y, h⟩ := hc
  obtain ⟨k₁, β, hβ⟩ := hP
  obtain ⟨k₂, α, hα⟩ := ha
  refine ⟨κ + k₁ + k₂, x * t ^ k₁ * α + y * t ^ k₂ * β, ?_⟩
  calc t ^ (κ + k₁ + k₂) * U = t ^ κ * (t ^ k₁ * (t ^ k₂ * U)) := by ring
    _ = (x * P + y * a) * (t ^ k₁ * (t ^ k₂ * U)) := by rw [h]
    _ = x * P * t ^ k₁ * (t ^ k₂ * U) + y * a * t ^ k₂ * (t ^ k₁ * U) := by ring
    _ = x * P * t ^ k₁ * (a * α) + y * a * t ^ k₂ * (P * β) := by rw [hα, hβ]
    _ = (P * a) * (x * t ^ k₁ * α + y * t ^ k₂ * β) := by ring
end Formalism.MainNotions.UnusedSlot80.RatAlg
