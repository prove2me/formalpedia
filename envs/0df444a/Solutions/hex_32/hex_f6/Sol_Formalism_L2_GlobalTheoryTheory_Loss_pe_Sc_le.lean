-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pe_Sc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:16:31.469969+00:00
-- url     : https://prove2.me/submissions/16c9f39e-0b89-490d-b338-de9c74c88d46

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_85.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_scale_pos_alt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_ec.hex_5e.Thm_Formalism_MainNotions_Lnk_winC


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
theorem _root_.solution (sK : SizeK L) (sDel : SizeDel L) (h3 : 3 ≤ L.sc.x)
    (hE : L.sc.x ^ (7 : ℝ) ≤ Real.exp (1 / 2 * L.sc.x ^ (L.sc.eps / 4))) :
    L.Sc ≤ Real.exp (L.sc.x ^ (L.sc.eps / 4)) := by
  have hx := scale_pos_alt L.sc
  have hk0 : (0 : ℝ) ≤ (D.R.k : ℝ) := Nat.cast_nonneg _
  have hpos := L.Sc_pos
  rw [L.Sc_eq] at hpos
  have hD : 0 < (D.s.Del : ℝ) := by
    by_contra hcon
    have : (D.R.k : ℝ) * (4 * (D.s.Del : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hk0 (by linarith [not_lt.1 hcon])
    linarith
  have hDle : (D.s.Del : ℝ) ≤ Real.exp (L.sc.x ^ (L.sc.eps / 4) / 2) := by
    rw [← Real.exp_log hD]
    exact Real.exp_le_exp.mpr sDel.2.2.1
  have h4 : (4 : ℝ) * L.sc.x ^ (5 : ℝ) ≤ L.sc.x ^ (7 : ℝ) := by
    have e1 : L.sc.x ^ (7 : ℝ) = L.sc.x ^ (2 : ℝ) * L.sc.x ^ (5 : ℝ) := by
      rw [← Real.rpow_add hx]; norm_num
    rw [e1, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hx.le _)
  have hexp : Real.exp (L.sc.x ^ (L.sc.eps / 4)) =
      Real.exp (1 / 2 * L.sc.x ^ (L.sc.eps / 4)) * Real.exp (L.sc.x ^ (L.sc.eps / 4) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [L.Sc_eq, hexp]
  calc (D.R.k : ℝ) * (4 * (D.s.Del : ℝ)) = (4 * (D.R.k : ℝ)) * (D.s.Del : ℝ) := by ring
    _ ≤ Real.exp (1 / 2 * L.sc.x ^ (L.sc.eps / 4)) * Real.exp (L.sc.x ^ (L.sc.eps / 4) / 2) := by
        refine mul_le_mul ?_ hDle hD.le (Real.exp_pos _).le
        have := Lnk.winC sK
        linarith
end Formalism.L2.GlobalTheoryTheory.Loss
