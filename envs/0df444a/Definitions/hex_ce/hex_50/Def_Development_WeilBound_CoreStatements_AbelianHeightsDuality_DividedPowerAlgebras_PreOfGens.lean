-- Prove2me | Definitions.hex_ce.hex_50.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_PreOfGens
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_PreOfGens
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T09:42:50.657556+00:00
-- url     : https://prove2.me/theorems/ce5047be-a0d2-58cb-a6af-e27a124c8f86
-- title:
--   Pre Of Gens
-- statement:
--   Definitions and structural lemmas for Pre Of Gens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/PreOfGens.lean

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
namespace FubiniStudyChowHeightFormula₂.Adr
open PowerSeries Finset
variable {B : Type} [CommRing B]
def ser (g : ℕ → B) (a : B) : B⟦X⟧ := PowerSeries.mk fun n ↦ a ^ n * g n
def IsExp (f : B⟦X⟧) : Prop := ∀ m n, coeff m f * coeff n f = ((m + n).choose m : B) * coeff (m + n) f
end FubiniStudyChowHeightFormula₂.Adr


