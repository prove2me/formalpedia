-- Prove2me | Definitions.hex_18.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_KapIntegral
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_KapIntegral
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:22:17.098063+00:00
-- url     : https://prove2.me/theorems/18631504-c275-4144-9554-915287f847ed
-- title:
--   Kap Integral
-- statement:
--   Definitions and structural lemmas for Kap Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/KapIntegral.lean

import Mathlib
import Definitions.hex_08.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ESSymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabS.RPA
open MeasureTheory Filter Finset
open scoped NNReal ENNReal
variable {ι : Type} {W : ι → Type} [∀ i, MeasurableSpace (W i)]
variable {m : ∀ i, Measure (W i)} {L : ∀ i, Set (W i)} [∀ i, SigmaFinite (m i)]
instance Rm_sf (S : Finset ι) : SigmaFinite (Rm m L S) := by unfold Rm; infer_instance
end PI.VolStabS.RPA


