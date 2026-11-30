-- Prove2me | Definitions.hex_32.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsMore
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsMore
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T11:27:25.849123+00:00
-- url     : https://prove2.me/theorems/320bdcde-c454-5704-9f9b-5f8744b6d06e
-- title:
--   Hyps More
-- statement:
--   Definitions and structural lemmas for Hyps More, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/HypsMore.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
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
def SecOverLocalization.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (β : K → ℤ)
    (S' : Type) [CommRing S'] [Algebra S S'] [Algebra S' Ω] [IsScalarTower S S' Ω]
    (M : Submonoid S) [IsLocalization M S'],
    secOver S' y β = Submodule.span S' (secOver S y β : Set Ω)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


