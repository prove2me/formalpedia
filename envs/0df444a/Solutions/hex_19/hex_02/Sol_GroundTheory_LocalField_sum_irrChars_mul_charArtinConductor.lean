-- Prove2me | solution 1 for GroundTheory.LocalField.sum_irrChars_mul_charArtinConductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:50:39.407838+00:00
-- url     : https://prove2.me/submissions/29acf042-b136-42ca-89d9-740e62727a09

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_1e.hex_06.Def_GroundTheory_LocalFields_BrauerInductionInduced
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Theorems.hex_fa.hex_b0.Thm_GroundTheory_LocalField_charArtinConductor_sum
import Theorems.hex_db.hex_37.Thm_GroundTheory_LocalField_charArtinConductor_regular
import Theorems.hex_da.hex_2a.Thm_GroundTheory_LocalField_character_leftRegular_apply
import Theorems.hex_ea.hex_f9.Thm_GroundTheory_LocalField_character_leftRegular_eq_sum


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
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution :
    ∑ χ ∈ irrChars (L ≃ₐ[K] L), χ 1 * charArtinConductor K L χ =
      ((residueDegree K L * differentExponent K L : ℕ) : ℂ) := by
  classical
  rw [← charArtinConductor_regular, ← charArtinConductor_sum]
  congr 1
  rw [← character_leftRegular_eq_sum]
  funext σ
  rw [character_leftRegular_apply, Nat.card_eq_fintype_card]
end GroundTheory.LocalField
