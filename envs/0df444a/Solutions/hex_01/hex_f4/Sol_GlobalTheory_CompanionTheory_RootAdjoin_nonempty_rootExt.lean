-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RootAdjoin.nonempty_rootExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:32:45.175302+00:00
-- url     : https://prove2.me/submissions/5520f8c6-c61f-4626-a323-d0ba12ef6835

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootAdjoin
variable {p : ℕ} [NeZero p]
variable {D : Type} [CommRing D] {d : ℕ} (t : Fin d → D)
open AddMonoidAlgebra
namespace GlobalTheory.CompanionTheory.RootAdjoin
theorem _root_.solution : ∀ (p : ℕ), p.Prime → ∀ (D : Type) [CommRing D] {d : ℕ} (t : Fin d → D),
    Nonempty (RootExt p D t) := by
  intro p hp D _ d t
  haveI : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨rootExt t⟩
end GlobalTheory.CompanionTheory.RootAdjoin
