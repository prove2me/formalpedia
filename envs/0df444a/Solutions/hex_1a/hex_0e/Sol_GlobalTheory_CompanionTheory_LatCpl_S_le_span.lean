-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.S_le_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:52:40.988254+00:00
-- url     : https://prove2.me/submissions/159d0750-12fc-4694-892b-863241156909

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
import Theorems.hex_60.hex_ae.Thm_GlobalTheory_CompanionTheory_LatCpl_span_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCpl
open CrystallineSemistableComparison.Pb.Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
namespace GlobalTheory.CompanionTheory.LatCpl
theorem _root_.solution (i : ℕ) {x : B} (hx : x ∈ S f ξ l M i) : x ∈ Ideal.span {f ξ ^ i} := by
  have : S f ξ l M i ≤ (Ideal.span {f ξ ^ i}).toAddSubgroup := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨w, j, hj, rfl⟩
    exact Ideal.mul_mem_left _ _ (span_mono f ξ hj (dpE_mem f ξ l M j))
  exact this hx
end GlobalTheory.CompanionTheory.LatCpl
