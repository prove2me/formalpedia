-- Prove2me | solution 2 for Formalism.L2.KerInert.JetIntegrality.dl_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:03.193315+00:00
-- url     : https://prove2.me/submissions/03df2be6-d275-481f-8236-55c90f15127b

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_cb.hex_55.Thm_Formalism_L2_KerInert_JetIntegrality_integral_psubstX
import Theorems.hex_c0.hex_51.Thm_Formalism_L2_KerInert_JetIntegrality_integral_pderiv
import Theorems.hex_b2.hex_c6.Thm_Formalism_ELL_FormalGroupCubeJets_integral_pderiv
import Theorems.hex_09.hex_a3.Thm_Formalism_ELL_PadicLogarithmSubstitution_integralMv_mul
import Theorems.hex_82.hex_f9.Thm_Formalism_ELL_SubstitutionCoefficientCongruence_integral_pderiv
import Theorems.hex_a4.hex_2d.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_integral_pderiv
import Theorems.hex_2d.hex_9a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_integralMv_C
import Theorems.hex_cf.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_integralMv_mul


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
theorem _root_.solution (c : ℂ_[p]) (w : PowerSeries ℂ_[p]) (j : Fin r) (hc : IsIntP c)
    (hw : ∀ n, IsIntP (PowerSeries.coeff n w)) {G : MvPowerSeries (Fin r) ℂ_[p]} (hG : IntegralMv G) :
    IntegralMv (dl c w j G) :=
  RestC.integralMv_mul (RestC.integralMv_mul (RestC.integralMv_C hc) (integral_psubstX j hw)) (integral_pderiv j hG)
end Formalism.L2.KerInert.JetIntegrality
