-- Prove2me | solution 1 for GroundTheory.PAdicHodge.EigenWitt.fpbarToPreTilt_galFpbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:20:25.147516+00:00
-- url     : https://prove2.me/submissions/f403d79d-69b9-4be4-bfb6-cc43cd323419

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_ff.hex_c9.Def_GroundTheory_PAdicHodge_TiltField
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt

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
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "C♭" => Tilt ℂ_[p] NormedField.valuation (normInteger ℂ_[p]) normInteger_integers p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.EigenWitt
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (a : Fpbar p) :
    fpbarToPreTilt (galFpbar σ a) = galFlat σ (fpbarToPreTilt a) :=
  congrArg Subtype.val ((fpbarRangeEquiv (p := p)).apply_symm_apply
    ((((galFlat σ).comp fpbarToPreTilt).codRestrict _ (galFlat_mem_range σ)) a))
end GroundTheory.PAdicHodge.EigenWitt
