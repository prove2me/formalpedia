-- Prove2me | Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
-- name    : GroundTheory_PAdicHodge_WAKummerBCris
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:59:27.545959+00:00
-- url     : https://prove2.me/theorems/77e40ad2-6d20-5f3d-9e10-0a29f59f693b
-- title:
--   WAKummer BCris
-- statement:
--   Definitions and structural lemmas for WAKummer BCris, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerBCris.lean

import Mathlib
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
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
abbrev logTeichB {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) {x : 𝒪♭}
    (hx : PreTilt.untilt x - 1 ∈ Ideal.span {(p : 𝒪)}) : BCris hε :=
  algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) (algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (logTeich hx))
end ACris
end GroundTheory.PAdicHodge


