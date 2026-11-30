-- Prove2me | solution 1 for GlobalTheory.T.realization_unit_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:56:02.000166+00:00
-- url     : https://prove2.me/submissions/4e8957c1-06eb-4e5a-8e80-c13bc387e958

import Mathlib
import Definitions.hex_91.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealizationUnitClass
import Mathlib
import Definitions.hex_15.hex_35.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_OneSTr
import Definitions.hex_bb.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealizationUnitClassStatement
import Theorems.hex_d8.hex_76.Thm_GlobalTheory_CompanionTheory_KapUnit_rho_one_eval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Pb.Kap
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Λ A B K : Type} [CommRing Λ] [CommRing A] [CommRing B] [Field K] (C : Chain.{1} Λ A B K) (hC : C.Good) (P : Cup C), P.Good → ∀ h : Module.Dual K (C.V 0) →+ B, C.Rho P.oneS h → ∀ φ : Module.Dual K (C.V 0), h φ = C.o (φ P.oneV) := by
  first | exact @GlobalTheory.CompanionTheory.KapUnit.rho_one_eval | exact GlobalTheory.CompanionTheory.KapUnit.rho_one_eval | (intros; apply GlobalTheory.CompanionTheory.KapUnit.rho_one_eval <;> assumption)
end _root_.GlobalTheory.T
