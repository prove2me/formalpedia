-- Prove2me | Definitions.hex_39.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastSide
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastSide
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:20:05.782684+00:00
-- url     : https://prove2.me/theorems/39ca974b-b4c6-565f-b051-9341c8a0370a
-- title:
--   Imports Last Side
-- statement:
--   Definitions and structural lemmas for Imports Last Side, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsLastSide.lean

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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver mIdealOver)
def ZeroIdealEq.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (N : ℕ) (Ω : Type) [Field Ω] [Algebra S Ω] (x : Fin (N + 1) → Ω)
    (D : Kleiman.LineBundle S x) (n : ℤ) (m : ℕ) (s : Fin m → Ω), (∃ i, x i ≠ 0) → IsGraphGen D n s →
    ∀ σ : Ω, Kleiman.zeroIdeal D.toSubSystem σ =
      (IndefiniteRowSideFullHecke.Kleiman2.divIdeal S (graphVec x s) (graphDeg n) σ).comap
        (rename fun a : Fin (N + 1) => (⟨baseBlock, a⟩ : Σ k, graphIdx N m k))
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


