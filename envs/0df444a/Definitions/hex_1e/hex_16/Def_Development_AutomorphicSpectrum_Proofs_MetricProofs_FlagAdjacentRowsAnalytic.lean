-- Prove2me | Definitions.hex_1e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsAnalytic
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsAnalytic
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T23:08:48.488651+00:00
-- url     : https://prove2.me/theorems/1e169f24-0aaf-5ab9-9cc2-2fb408b92e22
-- title:
--   Flag Adjacent Rows Analytic
-- statement:
--   Definitions and structural lemmas for Flag Adjacent Rows Analytic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentRowsAnalytic.lean

import Mathlib
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Definitions.hex_e9.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapVarietiesArithmeticStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Pr
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def κ₁ (k₀ k : K) : Option K := if k = k₀ then none else some k
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Pr


