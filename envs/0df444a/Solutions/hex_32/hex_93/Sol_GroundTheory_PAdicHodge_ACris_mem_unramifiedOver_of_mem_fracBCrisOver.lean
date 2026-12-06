-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.mem_unramifiedOver_of_mem_fracBCrisOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:53:01.930297+00:00
-- url     : https://prove2.me/submissions/4278bad4-7616-4e6d-ad82-9cd6e9a33cb3

import Mathlib
import Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK
import Theorems.hex_3c.hex_9d.Thm_GroundTheory_PAdicHodge_ACris_mem_unramifiedClosure_of_mem_fracBCris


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
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
open GroundTheory.PAdicHodge.ACris
open scoped TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {y : PadicAlgCl p}
    (hy : algClToBdRFieldMaxUnramified K y ∈ fracBCrisOver K hε hζ) : y ∈ unramifiedOver K :=
  mem_unramifiedClosure_of_mem_fracBCris hε hζ hy
end GroundTheory.PAdicHodge.ACris
