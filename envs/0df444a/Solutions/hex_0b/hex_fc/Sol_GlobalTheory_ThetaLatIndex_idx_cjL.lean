-- Prove2me | solution 1 for GlobalTheory.ThetaLatIndex.idx_cjL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:23:37.588064+00:00
-- url     : https://prove2.me/submissions/49ceca1a-d57e-4ead-ab90-3fca6decebaf

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_af.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorCmDifferentIdealScaled
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_dc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeIndex
import Theorems.hex_84.hex_bb.Thm_GlobalTheory_ThetaLatIndex_cj_cj
import Theorems.hex_ac.hex_0e.Thm_GlobalTheory_ThetaLatIndex_cj_mem_std
import Theorems.hex_2f.hex_49.Thm_GlobalTheory_InertParity_idx_eq_relIndex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ThetaLatIndex
open GlobalTheory.InertSign GlobalTheory.ThetaLatImage
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
namespace GlobalTheory.ThetaLatIndex
theorem _root_.solution (L : Lat D N) : idx D (cjL L) = idx D L := by
  have e : (stdL D N).toAddSubgroup.map (cj D N) = (stdL D N).toAddSubgroup := by
    ext y
    refine ⟨?_, fun hy => ⟨cj D N y, cj_mem_std.2 hy, cj_cj y⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact cj_mem_std.2 hx
  rw [idx_eq_relIndex, idx_eq_relIndex]
  change (L.toAddSubgroup.comap (cj D N)).relIndex _ = _
  rw [AddSubgroup.relIndex_comap, e]
end GlobalTheory.ThetaLatIndex
