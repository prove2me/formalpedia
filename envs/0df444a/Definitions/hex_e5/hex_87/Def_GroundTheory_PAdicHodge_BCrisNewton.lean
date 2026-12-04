-- Prove2me | Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
-- name    : GroundTheory_PAdicHodge_BCrisNewton
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T14:48:02.305955+00:00
-- url     : https://prove2.me/theorems/e58773a9-d58a-5eec-b669-726cbbb2e078
-- title:
--   BCris Newton
-- statement:
--   Definitions and structural lemmas for BCris Newton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewton.lean

import Mathlib
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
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
section Abstract
end Abstract
namespace ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
def fracBCris : Subfield 𝔹dR := Subfield.closure (Set.range (iotaB hε hζ))
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
end ACris
end GroundTheory.PAdicHodge


