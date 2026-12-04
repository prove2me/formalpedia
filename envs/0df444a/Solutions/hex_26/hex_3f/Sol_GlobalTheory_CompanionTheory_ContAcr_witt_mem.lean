-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContAcr.witt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:14:22.052556+00:00
-- url     : https://prove2.me/submissions/79a57367-c56c-4c77-8499-76ac6d6d7795

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContAcr
open TopologicalSpace
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContAcr
theorem _root_.solution (D : PAlg l) (S : Subring D.W) (h2 : ∀ g, WittVector.teichmuller l g ∈ S) (k : ℕ) (w : D.W) :
    ∃ t ∈ S, ∃ r, w = t + (l : D.W) ^ k * r := by
  induction k with
  | zero => exact ⟨0, S.zero_mem, w, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht, r, rfl⟩ := ih
    have h0 : r - WittVector.teichmuller l (r.coeff 0) ∈ Ideal.span {(l : D.W)} := by
      rw [D.mem_span_l_iff, ← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h0
    refine ⟨t + (l : D.W) ^ k * WittVector.teichmuller l (r.coeff 0),
      S.add_mem ht (S.mul_mem (S.pow_mem (natCast_mem S l) k) (h2 _)), c, ?_⟩
    linear_combination ((l : D.W) ^ k) * hc
end GlobalTheory.CompanionTheory.ContAcr
