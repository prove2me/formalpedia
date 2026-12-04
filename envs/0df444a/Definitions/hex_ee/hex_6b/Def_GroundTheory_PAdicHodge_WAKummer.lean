-- Prove2me | Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
-- name    : GroundTheory_PAdicHodge_WAKummer
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T17:34:49.715999+00:00
-- url     : https://prove2.me/theorems/ee6bf787-52ae-5d0f-a43f-fee714f139c8
-- title:
--   WAKummer
-- statement:
--   Definitions and structural lemmas for WAKummer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean

import Mathlib
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open _root_.WittVector IsLocalRing
namespace GroundTheory.PAdicHodge
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
section Abstract
variable {R : Type*} [CommRing R]
end Abstract
end ACris
end GroundTheory.PAdicHodge


