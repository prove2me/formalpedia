-- Prove2me | Definitions.hex_7e.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClosedPtSkyscraper
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClosedPtSkyscraper
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:33:20.764973+00:00
-- url     : https://prove2.me/theorems/7e44615f-ca2a-50d8-8789-e47385dc837f
-- title:
--   Statements Closed Pt Skyscraper
-- statement:
--   Definitions and structural lemmas for Statements Closed Pt Skyscraper, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsClosedPtSkyscraper.lean

import Mathlib
import Definitions.hex_d6.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def ClosedPtSkyscraper.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type)
    [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
    (N : Type) [AddCommGroup N] [Module (MRingOver S ι) N] [Module S N] [IsScalarTower S (MRingOver S ι) N]
    (𝓝 : (K → ℤ) → Submodule S N) (P : Ideal (MRingOver S ι)) (d : K → ℤ),
    KH.IsMGraded S ι 𝓝 → IsClosedMultiPt P → (∀ p ∈ P, ∀ n : N, p • n = 0) →
    ∀ I : KH.Cell K ι 0, (∀ k, ∀ i ∈ I.1 k, (X ⟨k, i⟩ : MRingOver S ι) ∉ P) →
    ∀ y ∈ KH.locPart ι 𝓝 (KH.cellMon S I.1) d, ∃ z ∈ KH.cechZc ι 𝓝 d 0, z I = y
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


