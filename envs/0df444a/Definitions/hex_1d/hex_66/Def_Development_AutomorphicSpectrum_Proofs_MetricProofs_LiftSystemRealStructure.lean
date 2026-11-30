-- Prove2me | Definitions.hex_1d.hex_66.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftSystemRealStructure
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftSystemRealStructure
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:58:36.811638+00:00
-- url     : https://prove2.me/theorems/1d666a36-be4d-57f4-be39-8e08f8871880
-- title:
--   Lift System Real Structure
-- statement:
--   Definitions and structural lemmas for Lift System Real Structure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LiftSystemRealStructure.lean

import Mathlib
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_4b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullbackStatement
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
section Holo
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
end Holo
end GlobalTheory.CompanionTheory.Ar.PB.Cj


