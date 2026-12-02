-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FrobLc.fPhi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:14:54.082142+00:00
-- url     : https://prove2.me/submissions/f8723dcd-ef7a-4c0e-b80b-3c27e8b20341

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_16.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobIdem
import Theorems.hex_71.hex_06.Thm_GlobalTheory_CompanionTheory_FrobLc_pull_fix
import Theorems.hex_f3.hex_28.Thm_GlobalTheory_CompanionTheory_FrobLc_phi_lcM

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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrobLc
variable {l : ℕ} [Fact l.Prime]
variable {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.CompanionTheory.FrobLc
theorem _root_.solution : CrystallineSemistableComparison.E.FPhi := fun hN l _ H r K M n j x =>
  pull_fix (lcM hN H r M n) (phiMor M.P n) j (phi_lcM hN H r M n j) ((pts H r M (𝟭 _) n).et 0 j x)
end GlobalTheory.CompanionTheory.FrobLc
