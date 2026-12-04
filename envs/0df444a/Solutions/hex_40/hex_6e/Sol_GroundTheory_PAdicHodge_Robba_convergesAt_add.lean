-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.convergesAt_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:06:49.75764+00:00
-- url     : https://prove2.me/submissions/5c933d4e-94e7-48b0-91f4-eed0c6c7c9c3

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add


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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Robba
variable {f g : Robba K} {ρ : ℝ}
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution (hρ : 0 < ρ) (hf : ConvergesAt f.coeff ρ) (hg : ConvergesAt g.coeff ρ) :
    ConvergesAt (f + g).coeff ρ := hf.add hρ hg
end GroundTheory.PAdicHodge.Robba
