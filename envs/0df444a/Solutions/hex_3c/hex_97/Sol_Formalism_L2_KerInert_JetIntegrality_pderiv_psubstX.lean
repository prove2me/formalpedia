-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.pderiv_psubstX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:17:46.04351+00:00
-- url     : https://prove2.me/submissions/b140d26b-9f47-4f37-a999-06ba42fa4e8d

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_ce.hex_f8.Thm_Formalism_G_LogCR_pderiv_psubst
import Theorems.hex_78.hex_b9.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_pderiv_psubst
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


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
variable {p : ℕ} [Fact p.Prime] {r : ℕ}
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution (i j : Fin r) (h : PowerSeries ℂ_[p]) :
    MvPowerSeries.pderiv ℂ_[p] j (PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin r) ℂ_[p]) h) =
      if i = j then PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin r) ℂ_[p])
        (PowerSeries.derivative ℂ_[p] h) else 0 := by
  rw [Formalism.G.LogCR.pderiv_psubst (MvPowerSeries.constantCoeff_X i)]
  split_ifs with hij
  · subst hij; rw [MvPowerSeries.pderiv_X_self, mul_one]
  · rw [MvPowerSeries.pderiv_X_of_ne hij, mul_zero]
end Formalism.L2.KerInert.JetIntegrality
