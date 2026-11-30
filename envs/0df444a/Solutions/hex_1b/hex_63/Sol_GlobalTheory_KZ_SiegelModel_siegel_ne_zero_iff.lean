-- Prove2me | solution 1 for GlobalTheory.KZ.SiegelModel.siegel_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:15.238468+00:00
-- url     : https://prove2.me/submissions/92af72b4-0c30-4ddc-829a-5c20419a685a

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Theorems.hex_64.hex_b3.Thm_GlobalTheory_KZ_SiegelModel_germ_sgC_ne_zero
import Theorems.hex_e0.hex_a1.Thm_GlobalTheory_KZ_SiegelModel_siegel_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.SiegelModel
open GlobalTheory.Sieg GlobalTheory.Sieg.Model
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (T : Tower Ω ε)
namespace GlobalTheory.KZ.SiegelModel
theorem _root_.solution {c : ℕ} {x : Fin 2 → ℚ} (h : admitted c x) :
    siegel T c x ≠ 0 ↔ T.an (siegel T c x) = ((sgC c x : ℂ → ℂ) : Mero) := by
  constructor
  · intro hne
    by_cases hex : ∃ f : T.K, T.an f = ((sgC c x : ℂ → ℂ) : Mero)
    · obtain ⟨f, hf⟩ := hex
      rw [siegel_eq T hf]
      exact hf
    · exact absurd (by unfold siegel; exact dif_neg hex) hne
  · intro hmem h0
    rw [h0, map_zero] at hmem
    exact germ_sgC_ne_zero h hmem.symm
end GlobalTheory.KZ.SiegelModel
