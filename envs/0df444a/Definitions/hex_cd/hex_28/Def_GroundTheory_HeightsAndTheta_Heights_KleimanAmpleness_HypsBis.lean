-- Prove2me | Definitions.hex_cd.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsBis
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsBis
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:32:22.548646+00:00
-- url     : https://prove2.me/theorems/cd289c4c-a17b-52ab-a902-5999658ea14a
-- title:
--   Hyps Bis
-- statement:
--   Definitions and structural lemmas for Hyps Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/HypsBis.lean

import Mathlib
import Definitions.hex_a0.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalEqZeroOfMemSatIdealModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver)
def QuotChartLift.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ) (e : ι k₀ ≃ Fin (N + 1))
    (J : Ideal (MRingOver S ι)) (γ : K → ℤ) (w : (∀ k, ι k) → Ω),
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y k₀ →
    (∀ d : ∀ k, ι k, (∀ k, y ⟨k, d k⟩ ≠ 0) → w d * genInv y γ d ∈ chartRingOver S y d) →
    (∀ d d' : ∀ k, ι k, (∀ k, y ⟨k, d k⟩ ≠ 0) → (∀ k, y ⟨k, d' k⟩ ≠ 0) →
      (w d - w d') * genInv y γ d ∈
        Submodule.span ↥(chartRingOver S y d ⊔ chartRingOver S y d') (dehom S y J d)) →
    ∀ i, baseVec y k₀ e i ≠ 0 → ∃ s : Ω, ∀ d : ∀ k, ι k, (∀ k, y ⟨k, d k⟩ ≠ 0) →
      s * genInv y γ d ∈ overRing (S := S) y k₀ e d i ∧
        (s - w d) * genInv y γ d ∈ Submodule.span ↥(overRing (S := S) y k₀ e d i) (dehom S y J d)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


