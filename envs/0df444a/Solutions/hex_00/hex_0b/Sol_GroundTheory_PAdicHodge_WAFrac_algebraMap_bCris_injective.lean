-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.algebraMap_bCris_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:13:08.681303+00:00
-- url     : https://prove2.me/submissions/d5fd3d8a-423b-42e1-ae82-a7a48e067124

import Mathlib
import Definitions.hex_d8.hex_c9.Def_GroundTheory_PAdicHodge_WAFracLemmaO
import Definitions.hex_f6.hex_6a.Def_GroundTheory_PAdicHodge_WAFracHelp
import Definitions.hex_1d.hex_75.Def_GroundTheory_PAdicHodge_WAFracAlg
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
import Theorems.hex_1d.hex_ac.Thm_GroundTheory_PAdicHodge_WAFrac_periodTPlus_ne_zero
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_2a.hex_d5.Thm_GroundTheory_PAdicHodge_WAFrac_isDomain_bCrisPlus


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
include hε hζ
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution :
    Function.Injective (algebraMap (BCrisPlus ℂ_[p] p) (BCris hε)) := by
  have := isDomain_bCrisPlus (p := p)
  exact IsLocalization.injective (M := Submonoid.powers (periodTPlus hε)) (BCris hε)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (periodTPlus_ne_zero hε hζ))
end GroundTheory.PAdicHodge.WAFrac
