-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.smulCommClass_galBAction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:11:30.408826+00:00
-- url     : https://prove2.me/submissions/b34ab5c1-2722-4a17-b3d5-bac0fb4ab8ab

import Mathlib
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Theorems.hex_f8.hex_ec.Thm_GroundTheory_PAdicHodge_ACris_galB_algebraMap_padic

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
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution :
    letI := galBAction (K := K) hε
    SMulCommClass Gal(PadicAlgCl p/K) ℚ_[p] (BCris hε) :=
  let _ := galBAction (K := K) hε
  ⟨fun σ q x => (congrArg (galB hε σ) (Algebra.smul_def q x)).trans
    ((map_mul (galB hε σ) _ _).trans ((congrArg (· * galB hε σ x) (galB_algebraMap_padic hε σ q)).trans
      (Algebra.smul_def q (galB hε σ x)).symm))⟩
end GroundTheory.PAdicHodge.ACris
