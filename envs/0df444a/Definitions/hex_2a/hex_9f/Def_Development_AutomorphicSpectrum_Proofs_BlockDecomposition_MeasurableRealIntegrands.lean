-- Prove2me | Definitions.hex_2a.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRealIntegrands
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRealIntegrands
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:05.228985+00:00
-- url     : https://prove2.me/theorems/2a9f66d2-1b69-516f-9beb-ff342d333ac3
-- title:
--   Measurable Real Integrands
-- statement:
--   Definitions and structural lemmas for Measurable Real Integrands, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealIntegrands.lean

import Mathlib
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sec2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst
namespace GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas
variable {α : Type*} [MeasurableSpace α]
def MM (A : α → Mt) : Prop := ∀ i j, Measurable fun a => A a i j
end GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Meas
end


