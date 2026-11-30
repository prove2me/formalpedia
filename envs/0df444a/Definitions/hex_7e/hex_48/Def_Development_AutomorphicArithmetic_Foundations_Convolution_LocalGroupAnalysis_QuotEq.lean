-- Prove2me | Definitions.hex_7e.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotEq
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:18:18.387549+00:00
-- url     : https://prove2.me/theorems/7e4807e3-9439-4904-9dc0-3487182d6683
-- title:
--   Quot Eq
-- statement:
--   Definitions and structural lemmas for Quot Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/QuotEq.lean

import Definitions.hex_83.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ENNReal
namespace UpperTheory.ConvolutionTheory.G
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {T : Type} [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] [LocallyCompactSpace T] [T2Space T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T] {μ : Measure G} {j : T →* G} {ν : Measure T}
end
end UpperTheory.ConvolutionTheory.G


