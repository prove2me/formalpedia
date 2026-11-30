-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pe_Y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:45:17.696696+00:00
-- url     : https://prove2.me/submissions/f609a352-2116-4be9-8445-518ab7d9eeab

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
import Theorems.hex_2c.hex_3a.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_rho_nonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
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
theorem _root_.solution (K : G.Consts) (hK : K.Nonneg) (Cr : ℝ) (hCr1 : 1 ≤ Cr) (hCr : Cr ≤ L.sc.x)
    (hρ : G.rhoB D K L.sc ≤ L.sc.x ^ (-2 : ℝ)) :
    1 ≤ L.sc.X' * (1 + Cr * G.rhoB D K L.sc) ∧ L.sc.X' * (1 + Cr * G.rhoB D K L.sc) ≤ 2 * L.sc.X' := by
  have hx := scale_pos_alt L.sc
  have h0 := pe_rho_nonneg (L := L) K hK
  have hX : 1 ≤ L.sc.X' := by
    unfold Scale.X'
    exact Real.one_le_exp (Real.rpow_nonneg hx.le _)
  have hc : 0 ≤ Cr * G.rhoB D K L.sc := mul_nonneg (by linarith) h0
  have hc1 : Cr * G.rhoB D K L.sc ≤ 1 := by
    calc Cr * G.rhoB D K L.sc ≤ L.sc.x * L.sc.x ^ (-2 : ℝ) := mul_le_mul hCr hρ h0 hx.le
      _ ≤ L.sc.x ^ ((-2 : ℝ) + 1) := pe_absorb L.sc (le_refl _) _
      _ ≤ L.sc.x ^ (0 : ℝ) := Lnk.rpow_mono' _ (by norm_num)
      _ = 1 := Real.rpow_zero _
  constructor
  · nlinarith
  · nlinarith
end Formalism.L2.GlobalTheoryTheory.Loss
