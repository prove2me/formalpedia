-- Prove2me | solution 1 for CompanionTheory.WaveGrid.Coef.kfin_ckOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:29:24.801896+00:00
-- url     : https://prove2.me/submissions/7814a9ad-66e0-4d26-940e-8aa718e2bcc2

import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Definitions.hex_1f.hex_05.Def_CompanionTheory_AutomorphicTheory_BesselSmoothness_BesselSmoothOf
import Definitions.hex_86.hex_bf.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EqShift
import Definitions.hex_69.hex_76.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefFacts
import Theorems.hex_a5.hex_08.Thm_CompanionTheory_WaveGrid_Coef_kfin_wsp
import Theorems.hex_67.hex_55.Thm_CompanionTheory_LimBd_Main_wsp_ckOn
import Theorems.hex_42.hex_16.Thm_Formalism_FourierDecayAlt_P_Qb1_ckOn_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Coef
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP PI.UpqRep CompanionTheory.LimBd.Main
open scoped InnerProductSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [CompleteSpace Wp]
  {ε : Fin (2 * r + k + 1) → Bool} {μ : Fin (2 * r + k + 1) → ℝ} {f : B.Mat k r → (Wq →L[ℂ] Wp)}
namespace CompanionTheory.WaveGrid.Coef
theorem _root_.solution (hK : PI.KFinSmooth) (hS : CoefSmooth) (hf : KFinDSCoef ε μ f) : B.CkOn ⊤ (B.GV k r) f := by
  obtain ⟨F, hF, he⟩ := kfin_wsp hf
  exact Qb1.ckOn_congr he (wsp_ckOn hK hS hF)
end CompanionTheory.WaveGrid.Coef
