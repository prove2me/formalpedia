-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.bCris_isRegular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:28:42.468842+00:00
-- url     : https://prove2.me/submissions/75e39232-5adb-4643-9040-6414ddae8dad

import Mathlib
import Definitions.hex_ad.hex_71.Def_GroundTheory_PAdicHodge_BCrisRegularSenTate
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Theorems.hex_ec.hex_e0.Thm_GroundTheory_PAdicHodge_ACris_isDomain_bCris
import Theorems.hex_68.hex_79.Thm_GroundTheory_PAdicHodge_ACris_isRegular_bCris
import Theorems.hex_10.hex_15.Thm_GroundTheory_PAdicHodge_ACris_senTateCharacters
import Theorems.hex_35.hex_ca.Thm_GroundTheory_PAdicHodge_ACris_smulCommClass_galBAction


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
open Module
variable {p : ℕ} [hp : Fact p.Prime]
open GroundTheory.PAdicHodge.ACris
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
include hζ
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K] :
    letI := isDomain_bCris hε hζ
    letI := galBAction (K := K) hε
    haveI := smulCommClass_galBAction (K := K) hε
    IsRegular Gal(PadicAlgCl p/K) ℚ_[p] (BCris hε) :=
  isRegular_bCris hε hζ senTateCharacters
end GroundTheory.PAdicHodge.ACris
