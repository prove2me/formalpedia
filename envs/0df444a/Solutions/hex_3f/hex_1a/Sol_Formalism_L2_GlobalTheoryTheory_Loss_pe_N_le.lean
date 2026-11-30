-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pe_N_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:39.713942+00:00
-- url     : https://prove2.me/submissions/467b4018-4e0b-435f-9730-8062d471470a

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_85.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_scale_pos_alt
import Theorems.hex_4b.hex_49.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_absorb
import Theorems.hex_f1.hex_c9.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_m_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ec.hex_5e.Thm_Formalism_MainNotions_Lnk_winC
import Theorems.hex_ca.hex_cd.Thm_P2M_Formalism_MainNotions_Lnk_rpow_mono__bf202abde2c4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (sM : SizeM L) (sK : SizeK L) (h3 : 3 ≤ L.sc.x) {e : ℝ} (he : 40 ≤ e) (hc : L.Ct + 3 ≤ e) :
    ((D.R.N D.R.m : ℕ) : ℝ) ≤ L.sc.x ^ e := by
  have hx := scale_pos_alt L.sc
  have hN : ((D.R.N D.R.m : ℕ) : ℝ) = (D.R.k : ℝ) + (D.R.m : ℝ) * ((D.R.t : ℝ) + 1) := by
    unfold Ranks.N
    push_cast
    ring
  have ht1 : (1 : ℝ) ≤ (D.R.t : ℝ) := by exact_mod_cast D.R.t_odd.pos
  have hp : 0 ≤ L.sc.x ^ (e - 1) := Real.rpow_nonneg hx.le _
  have a1 : (D.R.k : ℝ) ≤ L.sc.x ^ (e - 1) := (Lnk.winC sK).trans (Lnk.rpow_mono' _ (by linarith))
  have a2 : (D.R.t : ℝ) ≤ L.sc.x ^ (e - 2) := L.t_win.2.trans (Lnk.rpow_mono' _ (by linarith))
  have a3 : (D.R.m : ℝ) * ((D.R.t : ℝ) + 1) ≤ 2 * L.sc.x ^ (e - 1) := by
    calc (D.R.m : ℝ) * ((D.R.t : ℝ) + 1) ≤ L.sc.x * (2 * L.sc.x ^ (e - 2)) :=
          mul_le_mul (pe_m_le sM) (by linarith) (by linarith) hx.le
      _ = 2 * (L.sc.x * L.sc.x ^ (e - 2)) := by ring
      _ ≤ 2 * L.sc.x ^ (e - 2 + 1) := by
          have := pe_absorb L.sc (le_refl L.sc.x) (e - 2)
          linarith
      _ = 2 * L.sc.x ^ (e - 1) := by
          congr 2; ring
  have a4 := pe_absorb L.sc h3 (e - 1)
  rw [show e - 1 + 1 = e by ring] at a4
  rw [hN]
  linarith
end Formalism.L2.GlobalTheoryTheory.Loss
