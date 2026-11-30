-- Prove2me | Definitions.hex_b5.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreRest
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreRest
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:19:42.649672+00:00
-- url     : https://prove2.me/theorems/b5a547a6-d0d1-5a5e-8096-ebac9e169fa6
-- title:
--   Imports More Rest
-- statement:
--   Definitions and structural lemmas for Imports More Rest, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsMoreRest.lean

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
def GenericFibreScalars.Statement : Prop :=
  ∀ (S : Type) [CommRing S] [IsDomain S] (F : Type) [Field F] [Algebra S F] (Ω : Type) [Field Ω] [Algebra S Ω]
    [Algebra F Ω] [IsScalarTower S F Ω] [IsFractionRing S F] (N N' : ℕ) (x : Fin (N + 1) → Ω)
    (x' : Fin (N' + 1) → Ω),
    IsNoetherianRing S → x' ≠ 0 → Kleiman.IsDomination S x x' →
    IndefiniteRowSideFullHecke.Kleiman2.SameModel F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) →
    ∀ (i : Fin (N + 1)) (hi : x i ≠ 0), ∀ b ∈ Kleiman.domRing S x x' i, ∃ s : S,
      algebraMap S Ω s ≠ 0 ∧ algebraMap S Ω s * b ∈ Kleiman.chartRing S x (Kleiman.singleChart hi)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


