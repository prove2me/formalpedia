-- Prove2me | Definitions.hex_f6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InnerRightRegularRepSubEqIntervalIntegralDerivat
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InnerRightRegularRepSubEqIntervalIntegralDerivat
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T02:14:29.266276+00:00
-- url     : https://prove2.me/theorems/f633aef7-134a-536f-a82e-3e74b22ba453
-- title:
--   Inner Right Regular Rep Sub Eq Interval Integral Derivat
-- statement:
--   Definitions and structural lemmas for Inner Right Regular Rep Sub Eq Interval Integral Derivat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InnerRightRegularRepSubEqIntervalIntegralDerivat.lean

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary
namespace GlobalTheory.AutomorphicL2Unitary
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ] {μ : Measure G}
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
end GlobalTheory.AutomorphicL2Unitary


