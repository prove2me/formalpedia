-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaLoc.mon_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:59:39.082862+00:00
-- url     : https://prove2.me/submissions/d41b3abf-0b73-4361-be8c-f9fb3c8a981d

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMulPowEqIncl
import Definitions.hex_a9.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartExtendBaseChange
import Theorems.hex_aa.hex_a8.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_ThetaLoc_mon_congr
import Theorems.hex_86.hex_4a.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_mon_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaLoc
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaLoc
theorem _root_.solution {ι : Type} {M : AddSubmonoid (Gam n d)} (s : Finset ι) (g : ι → Gam n d) (hg : ∀ j, g j ∈ M) :
    mon K (∑ j ∈ s, g j) (sum_mem fun j _ => hg j) = ∏ j ∈ s, mon K (g j) (hg j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact mon_congr (K := K) Finset.sum_empty _ M.zero_mem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih, mon_mul]
    exact mon_congr (Finset.sum_insert ha) _ _
end GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaLoc
