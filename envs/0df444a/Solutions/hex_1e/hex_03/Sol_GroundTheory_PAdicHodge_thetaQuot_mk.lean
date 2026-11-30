-- Prove2me | solution 1 for GroundTheory.PAdicHodge.thetaQuot_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:59:35.21804+00:00
-- url     : https://prove2.me/submissions/75387478-3cee-4eef-bbca-3ddfed56c72d

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl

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
open IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable (p : ℕ) [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
namespace GroundTheory.PAdicHodge
theorem _root_.solution (n : ℕ) (x : 𝔹) :
    thetaQuot p n (Ideal.Quotient.mk _ x) = thetaAlgHom p x := rfl
end GroundTheory.PAdicHodge
