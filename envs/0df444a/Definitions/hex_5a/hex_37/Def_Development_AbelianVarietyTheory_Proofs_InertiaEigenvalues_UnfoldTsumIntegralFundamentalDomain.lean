-- Prove2me | Definitions.hex_5a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldTsumIntegralFundamentalDomain
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldTsumIntegralFundamentalDomain
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:38:46.89727+00:00
-- url     : https://prove2.me/theorems/5a370bfe-a9cb-40fa-85d7-56f955d37ae5
-- title:
--   Unfold Tsum Integral Fundamental Domain
-- statement:
--   Definitions and structural lemmas for Unfold Tsum Integral Fundamental Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnfoldTsumIntegralFundamentalDomain.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
namespace GlobalTheory
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [ν.IsHaarMeasure]
    {Γ : Subgroup G} [Countable Γ] {𝓖 : Set G}
end
end GlobalTheory


