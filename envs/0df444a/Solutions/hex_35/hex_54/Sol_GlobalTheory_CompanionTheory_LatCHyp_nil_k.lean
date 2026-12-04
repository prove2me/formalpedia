-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCHyp.nil_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:51:48.135485+00:00
-- url     : https://prove2.me/submissions/3a2f61a4-1c78-4339-bb48-4637e9a88094

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_85.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfEquiv
import Theorems.hex_34.hex_d2.Thm_GlobalTheory_CompanionTheory_LatCHyp_t_dvd_xiB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCHyp
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LatCHyp
theorem _root_.solution (k : ℕ) : fk l k (xi0 l) ^ k = 0 := by
  change Ideal.Quotient.mk _ (xiB l) ^ k = 0
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.mem_span_singleton.2 (pow_dvd_pow_of_dvd (t_dvd_xiB l) k))
end GlobalTheory.CompanionTheory.LatCHyp
