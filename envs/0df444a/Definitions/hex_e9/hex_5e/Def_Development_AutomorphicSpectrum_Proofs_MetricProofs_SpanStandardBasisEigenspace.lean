-- Prove2me | Definitions.hex_e9.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SpanStandardBasisEigenspace
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_SpanStandardBasisEigenspace
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T17:28:18.133362+00:00
-- url     : https://prove2.me/theorems/e95e035c-e74e-5ec2-b92a-cd1f2485a899
-- title:
--   Span Standard Basis Eigenspace
-- statement:
--   Definitions and structural lemmas for Span Standard Basis Eigenspace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SpanStandardBasisEigenspace.lean

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Univ.Frames
variable {E : Type} [Field E] [NumberField E] {Ψ : Type} {j j' g : ℕ}
end GlobalTheory.CompanionTheory.Ar.Cusp.Univ.Frames


