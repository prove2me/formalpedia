-- Prove2me | Definitions.hex_e0.hex_3f.Def_GroundTheory_PAdicHodge_FontaineLemmaPhi
-- name    : GroundTheory_PAdicHodge_FontaineLemmaPhi
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:07:39.558932+00:00
-- url     : https://prove2.me/theorems/e03ff302-f361-5a5e-9714-e6fe819d959c
-- title:
--   Fontaine Lemma Phi
-- statement:
--   Definitions and structural lemmas for Fontaine Lemma Phi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemmaPhi.lean

import Mathlib
import Definitions.hex_b0.hex_9e.Def_GroundTheory_PAdicHodge_FontaineLemmaAInf
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_b1.hex_84.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_FontainePhiPowerSubgroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.PAdicHodge
open _root_.WittVector
section Iteration
variable {A R ι : Type*} [CommRing A] [CommRing R]
end Iteration
namespace ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
section Theta
variable [CharZero K]
end Theta
end ACris
end GroundTheory.PAdicHodge


