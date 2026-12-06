-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.mem_unramifiedClosure_of_mem_fracBCris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:02:24.178419+00:00
-- url     : https://prove2.me/submissions/01deeca8-eb76-425b-84a9-0ee20b1cf678

import Mathlib
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Theorems.hex_00.hex_17.Thm_GroundTheory_PAdicHodge_ACris_isACrisFraction_of_mem_fracBCris
import Theorems.hex_1b.hex_17.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mem_unramifiedClosure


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
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {y : PadicAlgCl p}
    (hy : algClToBdRField p y ∈ fracBCris hε hζ) : y ∈ unramifiedClosure p :=
  (isACrisFraction_of_mem_fracBCris hε hζ hy).mem_unramifiedClosure
end GroundTheory.PAdicHodge.ACris
