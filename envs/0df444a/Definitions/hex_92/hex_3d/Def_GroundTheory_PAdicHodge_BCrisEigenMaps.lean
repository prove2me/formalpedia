-- Prove2me | Definitions.hex_92.hex_3d.Def_GroundTheory_PAdicHodge_BCrisEigenMaps
-- name    : GroundTheory_PAdicHodge_BCrisEigenMaps
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:09:46.278034+00:00
-- url     : https://prove2.me/theorems/923d6310-807d-54be-96e6-bdbff30bcd54
-- title:
--   BCris Eigen Maps
-- statement:
--   Definitions and structural lemmas for BCris Eigen Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenMaps.lean

import Mathlib
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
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
namespace GroundTheory.PAdicHodge
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
def aInfToBCris : AInf ℂ_[p] p →+* BCris hε :=
  (algebraMap (BCrisPlus ℂ_[p] p) (BCris hε)).comp
    ((algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p)).comp (algebraMap (AInf ℂ_[p] p) (ACris ℂ_[p] p)))
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
end ACris
end GroundTheory.PAdicHodge


