-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CrisLog.dpw_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:06:52.371148+00:00
-- url     : https://prove2.me/submissions/632ed987-25a8-428e-8733-408f6b96ee29

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_14.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLogUnique
import Theorems.hex_6d.hex_c8.Thm_P2M_GlobalTheory_CompanionTheory_CrisLog_dpw_mul__590c3e3b3bd6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CrisLog
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.CrisLog
theorem _root_.solution (A : PAlg l) {x : A.W} (hx : A.th x = 0) (k : ℕ) : dpw k x ∈ A.Acr0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)
  rw [dpw_mul']
  exact mul_mem (pow_mem (Subalgebra.algebraMap_mem _ c) k) (A.dpw_xi_mem k)
end GlobalTheory.CompanionTheory.CrisLog
