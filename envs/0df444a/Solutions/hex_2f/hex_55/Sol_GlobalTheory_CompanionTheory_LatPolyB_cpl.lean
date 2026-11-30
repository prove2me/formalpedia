-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatPolyB.cpl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:29:41.327906+00:00
-- url     : https://prove2.me/submissions/ba0ddb98-c17b-4143-bc16-c29698a2fa7a

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_e1.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedPolyLatticeHyp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers CrystallineSemistableComparison.Pb Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatPolyB
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LatPolyB
theorem _root_.solution : IsAdicComplete (Ideal.span {((l : ℕ) : ℤ_[l][X] ⧸ Ideal.span {(X : ℤ_[l][X])})})
    (ℤ_[l][X] ⧸ Ideal.span {(X : ℤ_[l][X])}) := by
  have h : IsAdicComplete (Ideal.span {(l : ℤ_[l])}) ℤ_[l] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]; infer_instance
  have e : (Ideal.span {(l : ℤ_[l])}).map ((quotX l).symm : ℤ_[l] →+* _) =
      Ideal.span {((l : ℕ) : ℤ_[l][X] ⧸ Ideal.span {(X : ℤ_[l][X])})} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  rw [← e]
  exact (IsAdicComplete.congr_ringEquiv _ (quotX l).symm).2 h
end GlobalTheory.CompanionTheory.LatPolyB
