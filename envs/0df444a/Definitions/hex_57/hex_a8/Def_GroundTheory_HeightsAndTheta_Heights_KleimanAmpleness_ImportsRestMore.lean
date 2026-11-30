-- Prove2me | Definitions.hex_57.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:52:54.995159+00:00
-- url     : https://prove2.me/theorems/57a8db1c-096d-59fc-8fd8-035fce9643e7
-- title:
--   Imports Rest More
-- statement:
--   Definitions and structural lemmas for Imports Rest More, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsRestMore.lean

import Mathlib
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver)
def PullSecsModel.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K₁ : Type) [Fintype K₁] (ι₁ : K₁ → Type) [∀ k, Fintype (ι₁ k)]
    (K₀ : Type) [Fintype K₀] [DecidableEq K₀] (ι₀ : K₀ → Type) [∀ k, Fintype (ι₀ k)]
    (Ω : Type) [Field Ω] [Algebra S Ω] (y₁ : (Σ k, ι₁ k) → Ω) (y₀ : (Σ k, ι₀ k) → Ω) (k₀ : K₀)
    (N N' : ℕ) (e : ι₀ k₀ ≃ Fin (N + 1)) (x : Fin (N + 1) → Ω) (x' : Fin (N' + 1) → Ω),
    x = IndefiniteRowSideFullHecke.Kleiman2.blockVec y₀ k₀ ∘ e.symm → IsNoetherianRing S → (∀ k, ∃ i, y₁ ⟨k, i⟩ ≠ 0) → IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y₀ k₀ →
    IndefiniteRowSideFullHecke.Kleiman2.Dominates S y₁ y₀ → IndefiniteRowSideFullHecke.Kleiman2.SameModel S y₁ (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') →
    ∀ (Q : Kleiman.LineBundle S x) (β : K₀ → ℤ),
      (∀ c : ℤ, (Q.twist (Kleiman.twistSys S x c)).secs =
        secOver S y₀ (β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀)) →
      Kleiman.pullSecs x' Q.toSubSystem = secOver S (IndefiniteRowSideFullHecke.Kleiman2.joinVec y₁ y₀) (IndefiniteRowSideFullHecke.Kleiman2.pullDeg β)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


