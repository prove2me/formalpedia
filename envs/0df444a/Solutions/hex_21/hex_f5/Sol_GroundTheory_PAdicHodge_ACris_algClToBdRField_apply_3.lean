-- Prove2me | solution 3 for GroundTheory.PAdicHodge.ACris.algClToBdRField_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:22:19.349627+00:00
-- url     : https://prove2.me/submissions/42a08a71-5f42-415d-b80f-4dee07bc2ccd

import Mathlib
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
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
theorem solution (k : PadicAlgCl p) :
    algClToBdRField p k = algebraMap 𝔹 𝔹dR (algClToBdR p k) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold algClToBdRField; try unfold algebraMap; try unfold algClToBdR; first | rfl | simp_all | ring | omega | grind | aesop)
