-- Prove2me | Definitions.hex_f7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraRest
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraRest
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:54:17.523449+00:00
-- url     : https://prove2.me/theorems/f769544d-061f-5389-994e-2eabd2ed7ae9
-- title:
--   Imports Extra Rest
-- statement:
--   Definitions and structural lemmas for Imports Extra Rest, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsExtraRest.lean

import Mathlib
import Definitions.hex_ac.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsModelWithBaseExOPnPt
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
def ModelWithBaseLocalization.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) (ι : K → Type) (Ω : Type) [Field Ω] [Algebra S Ω]
    (y : (Σ k, ι k) → Ω) (k₀ : K)
    (S' : Type) [CommRing S'] [Algebra S S'] [Algebra S' Ω] [IsScalarTower S S' Ω]
    (M : Submonoid S) [IsLocalization M S'],
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y k₀ → IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S' y k₀
example (h : ModelWithBaseLocalization.Statement) :=
  h exO Unit (IndefiniteRowSideFullHecke.Kleiman2.pnIdx 1) (IndefiniteRowSideFullHecke.Kleiman2.pnField exF 1) (IndefiniteRowSideFullHecke.Kleiman2.pnPt exF 1) () exF
    (nonZeroDivisors exO) isModelWithBase_exO_pnPt
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


