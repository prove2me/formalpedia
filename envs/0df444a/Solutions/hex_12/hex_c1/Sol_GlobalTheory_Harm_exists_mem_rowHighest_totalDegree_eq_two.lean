-- Prove2me | solution 1 for GlobalTheory.Harm.exists_mem_rowHighest_totalDegree_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:56.877736+00:00
-- url     : https://prove2.me/submissions/200cbb0d-2e69-4020-a59c-f9803773d854

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Theorems.hex_9b.hex_17.Thm_GlobalTheory_Harm_totalDegree_basePoly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution :
    ∃ P ∈ rowHighest ℤ (fun (_ : Unit) (_ : Fin 1) => 1) (fun _ (_ : Fin 1) => 1),
      P = (X (xVar () 0 0) * X (yVar () 0 1) : Poly ℤ Unit 1 1 (Fin 2)) ∧ P.totalDegree = 2 :=
  ⟨_, basePoly_mem_rowHighest (show 1 + 1 ≤ 2 from le_rfl) _ _,
    by simp [basePoly, minorProd, xMinor, yMinor, baseCovec, baseVec],
    by rw [totalDegree_basePoly]; decide⟩
end GlobalTheory.Harm
