-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.sum_sharp_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:26:33.155589+00:00
-- url     : https://prove2.me/submissions/c4c89e3f-49a2-43fb-bc96-946c508472cd

import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_3d.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantToZModPow
import Definitions.hex_6b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulSubEqZeroOfSum
import Theorems.hex_c9.hex_24.Thm_GlobalTheory_CompanionTheory_ContUniv_sharp_sum
import Theorems.hex_e5.hex_39.Thm_CrystallineSemistableComparison_PAlg_IsTest_idem
import Theorems.hex_f5.hex_04.Thm_GlobalTheory_CompanionTheory_ContFn_complete
import Theorems.hex_60.hex_f3.Thm_GlobalTheory_CompanionTheory_RootsLC_sharp_sum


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
theorem _root_.solution (A : PAlg l) {I : Type} [Fintype I] {e : I → A.A}
    (h : CompleteOrthogonalIdempotents e) : ∑ i, A.sharp (e i) = 1 := by
  have := (sharp_sum A Finset.univ e (fun i _ => h.idem i) (fun i _ j _ hij => h.ortho hij)).1
  rw [← this, h.complete]
  exact (map_one A.sharp)
end GlobalTheory.CompanionTheory.ContUniv
