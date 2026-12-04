-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.algebraMap_aCris_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:12:21.897249+00:00
-- url     : https://prove2.me/submissions/1ebabe8d-b143-4135-bef5-02cdf674e6dc

import Mathlib
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Theorems.hex_30.hex_07.Thm_GroundTheory_PAdicHodge_ACris_p_mem_nonZeroDivisors_aCris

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
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution :
    Function.Injective (algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p)) :=
  IsLocalization.injective (BCrisPlus ℂ_[p] p)
    (Submonoid.powers_le.2 p_mem_nonZeroDivisors_aCris)
end GroundTheory.PAdicHodge.ACris
