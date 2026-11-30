-- Prove2me | Definitions.hex_95.hex_06.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotOpen
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotOpen
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:12:53.055257+00:00
-- url     : https://prove2.me/theorems/9506dc19-9a65-5a5e-a08e-52f78548cf6b
-- title:
--   Quot Open
-- statement:
--   Definitions and structural lemmas for Quot Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/QuotOpen.lean

import Definitions.hex_83.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology
open scoped ENNReal Pointwise
namespace UpperTheory.ConvolutionTheory.G
section
variable {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [T2Space T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
def ext0 (U : Subgroup G) (r : U → ℝ≥0∞) : G → ℝ≥0∞ :=
  Function.extend (fun u : U => (u : G)) r 0
end
end UpperTheory.ConvolutionTheory.G


