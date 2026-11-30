-- Prove2me | Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMulRightInvariantOfCovolumeOne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMulRightInvariantOfCovolumeOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:45:46.61247+00:00
-- url     : https://prove2.me/theorems/b3dd4f5b-7dda-48c3-a20a-3f57f0201484
-- title:
--   Is Mul Right Invariant Of Covolume One
-- statement:
--   Definitions and structural lemmas for Is Mul Right Invariant Of Covolume One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsMulRightInvariantOfCovolumeOne.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
namespace GlobalTheory.UnipAvg
section Unimodular
variable {U : Type*} [Group U] [MeasurableSpace U] [MeasurableMul₂ U] [MeasurableInv U]
end Unimodular
section Average
variable {G U : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [Group U] [MeasurableSpace U] [MeasurableMul₂ U] [MeasurableInv U]
end Average
section Additive
variable {G A : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [AddGroup A] [MeasurableSpace A] [MeasurableAdd₂ A] [MeasurableNeg A]
end Additive
end GlobalTheory.UnipAvg


