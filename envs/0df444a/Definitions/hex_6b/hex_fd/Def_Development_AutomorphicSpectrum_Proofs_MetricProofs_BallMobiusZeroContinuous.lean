-- Prove2me | Definitions.hex_6b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusZeroContinuous
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusZeroContinuous
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T17:29:04.174519+00:00
-- url     : https://prove2.me/theorems/6bfdb9ec-60fc-58de-a189-57cf97010130
-- title:
--   Ball Mobius Zero Continuous
-- statement:
--   Definitions and structural lemmas for Ball Mobius Zero Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BallMobiusZeroContinuous.lean

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open Matrix GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict


