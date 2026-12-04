-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.exists_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:54:35.643808+00:00
-- url     : https://prove2.me/submissions/8e525db7-73b1-433c-a16d-7e2b77137b9b

import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_3d.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantToZModPow
import Definitions.hex_6b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulSubEqZeroOfSum
import Theorems.hex_3a.hex_21.Thm_CrystallineSemistableComparison_PAlg_frob_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContUniv
theorem _root_.solution (A : PAlg l) (a : A.A) :
    ∃ ρ : ℕ → A.A, ρ 0 = a ∧ ∀ m, ρ (m + 1) ^ l = ρ m := by
  choose g hg using A.frob_bijective.2
  refine ⟨fun m => g^[m] a, rfl, fun m => ?_⟩
  show (g^[m + 1] a) ^ l = g^[m] a
  rw [Function.iterate_succ_apply']
  exact hg _
end GlobalTheory.CompanionTheory.ContUniv
