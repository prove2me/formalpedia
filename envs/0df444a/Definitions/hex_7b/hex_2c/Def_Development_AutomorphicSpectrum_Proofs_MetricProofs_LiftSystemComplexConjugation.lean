-- Prove2me | Definitions.hex_7b.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftSystemComplexConjugation
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftSystemComplexConjugation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:17:56.502025+00:00
-- url     : https://prove2.me/theorems/7b2c906a-dd51-4bd2-a4fb-4e1491856a26
-- title:
--   Lift System Complex Conjugation
-- statement:
--   Definitions and structural lemmas for Lift System Complex Conjugation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LiftSystemComplexConjugation.lean

import Mathlib
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Cj GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.Cj
open Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end GlobalTheory.CompanionTheory.Ar.PB.Cj


