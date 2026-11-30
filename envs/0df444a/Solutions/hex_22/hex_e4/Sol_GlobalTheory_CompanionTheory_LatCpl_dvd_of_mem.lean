-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.dvd_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:53:40.435824+00:00
-- url     : https://prove2.me/submissions/dfc4d475-2526-4e59-a948-9fd14ca3e770

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
import Theorems.hex_39.hex_45.Thm_GlobalTheory_CompanionTheory_LatCpl_co_ne
import Theorems.hex_49.hex_06.Thm_GlobalTheory_CompanionTheory_LatCpl_l_ne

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
variable {f ξ l}
namespace GlobalTheory.CompanionTheory.LatCpl
theorem _root_.solution {m : ℕ} (h : Hyp f ξ l m) {i : ℕ} (hi : i < m) {w : W}
    (hw : f w * dpE f ξ l M i ∈ Ideal.span {f ξ ^ (i + 1)}) : ξ ∣ w := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hw
  have hc := co_ne (l_ne h) M i
  refine h.gr i hi w ((co l M i)⁻¹ • b) ?_
  rw [dpE_eq, mul_smul_comm, mul_comm b] at hb
  rw [mul_smul_comm, hb, smul_smul, inv_mul_cancel₀ hc, one_smul]
end GlobalTheory.CompanionTheory.LatCpl
