-- Prove2me | Definitions.hex_70.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailSide
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailSide
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T23:30:59.706192+00:00
-- url     : https://prove2.me/theorems/70feb29c-1b5f-5ab0-afcd-96d900d4d812
-- title:
--   Imports Tail Side
-- statement:
--   Definitions and structural lemmas for Imports Tail Side, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsTailSide.lean

import Mathlib
import Definitions.hex_4b.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BlockVecSegreJoin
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver)
def SegreTwist.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω),
    (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) → ∀ (β : K → ℤ) (c : ℤ),
      secOver S (segreJoin y) (IndefiniteRowSideFullHecke.Kleiman2.pullDeg β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg (Sum.inl ())) =
        secOver S y (β + fun _ => c)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


