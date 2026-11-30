-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.WR.D.FP_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T12:23:31.729839+00:00
-- url     : https://prove2.me/submissions/dc9b3b57-bf0b-49cb-8ab4-32f27fac9d3a

import Mathlib
import Definitions.hex_ed.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_DerivFA
import Definitions.hex_04.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ContinuousEvXI
import Definitions.hex_81.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ContinuousEvX
import Definitions.hex_44.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_DerivF
import Theorems.hex_20.hex_9c.Thm_PositivityTheory_Rg_Sw_WR_D_FP_eq_integral_Fi
import Theorems.hex_c9.hex_81.Thm_PositivityTheory_Rg_Sw_WR_D_FP_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.D
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR
variable {m n : ℕ} {ε : Fin m → Bool} {c t : ℝ}
namespace PositivityTheory.Rg.Sw.WR.D
theorem _root_.solution (hI : IntG) (hA : AlgA) (hc : 0 < c) {ι : Type*} (s : Finset ι) (f : ι → PX m n) :
    FP ε c t (∑ i ∈ s, f i) = ∑ i ∈ s, FP ε c t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext y
    simp only [Finset.sum_empty, Finset.sum_apply, Pi.zero_apply]
    rw [FP_eq_integral_Fi]
    simp [Fi, evX]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, FP_add hI hA hc, ih]
end PositivityTheory.Rg.Sw.WR.D
