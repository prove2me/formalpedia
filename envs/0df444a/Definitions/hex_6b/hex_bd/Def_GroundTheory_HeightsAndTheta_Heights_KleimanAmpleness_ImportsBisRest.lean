-- Prove2me | Definitions.hex_6b.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisRest
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisRest
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T23:18:37.092039+00:00
-- url     : https://prove2.me/theorems/6bbdd7c7-6c3f-515f-b784-48cd5b99d574
-- title:
--   Imports Bis Rest
-- statement:
--   Definitions and structural lemmas for Imports Bis Rest, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsBisRest.lean

import Mathlib
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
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
def BaseTwistSecs.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ) (e : ι k₀ ≃ Fin (N + 1))
    (x : Fin (N + 1) → Ω), x = IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm →
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y k₀ → ∀ c : ℤ,
      secOver S y (c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) = (Kleiman.twistSys S x c).secs
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


