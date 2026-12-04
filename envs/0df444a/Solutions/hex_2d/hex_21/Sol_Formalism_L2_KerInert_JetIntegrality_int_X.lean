-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.int_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:54:48.783617+00:00
-- url     : https://prove2.me/submissions/395ce803-31fb-4707-a297-b03f76fd2afc

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_03.hex_94.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_zero
import Theorems.hex_12.hex_05.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.JetIntegrality
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution : ∀ n, IsIntP (PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ_[p])) := fun n => by
  rw [PowerSeries.coeff_X]
  split_ifs
  · exact isPadicIntegral_one
  · exact isPadicIntegral_zero
end Formalism.L2.KerInert.JetIntegrality
