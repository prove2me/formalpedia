-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Untilt.isAdicComplete_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:09:23.369207+00:00
-- url     : https://prove2.me/submissions/ff226116-b442-49ed-aa72-328088dbbc89

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Definitions.hex_9f.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UntiltAdicComplete
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_CompanionTheory_Untilt_isAdicComplete_quotient
import Theorems.hex_31.hex_52.Thm_GlobalTheory_CompanionTheory_UntiltRegular_untilt_regular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Untilt
namespace GlobalTheory.CompanionTheory.Untilt
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l),
    IsAdicComplete (Ideal.span {(l : A.U)}) A.U := by
  intro l _ A
  have hc := isAdicComplete_quotient (l : A.W) A.xi (fun n x hx =>
    Ideal.mem_span_singleton.1 ((GlobalTheory.CompanionTheory.UntiltRegular.untilt_regular A).2.2 n x (Ideal.mem_span_singleton.2 hx)))
  have e : (l : A.U) = Ideal.Quotient.mk (Ideal.span {A.xi}) (l : A.W) := (map_natCast A.th l).symm
  rw [e]
  exact hc
end GlobalTheory.CompanionTheory.Untilt
