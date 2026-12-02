-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pd_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:16:23.579268+00:00
-- url     : https://prove2.me/submissions/00f9232c-87b4-4b55-ae06-7d795520a31c

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_95.hex_c9.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_a
import Theorems.hex_c3.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_aL
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_4e.hex_82.Thm_Formalism_MainNotions_Lnk_sc_a_pos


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds Formalism.LFunctionChainParameters.LErr
variable {D : D7} {L : SizeData₂ D} {X : G.Inst D L} {K : G.Consts} {Cr C bo : ℝ} {P : Par}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (tie : ParTie P L K C bo Cr) :
    ∀ t ∈ TTv D, 0 ≤ (ldAt X K C bo).at_ t ∧ (ldAt X K C bo).at_ t ≤ P.a * (1 + P.th) := by
  intro t ht
  unfold TTv at ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  show 0 ≤ ((G.aL L (D.R.ofNat s.val) : ℤ) : ℝ) ∧ ((G.aL L (D.R.ofNat s.val) : ℤ) : ℝ) ≤ _
  rw [pd_aL s hs, pd_a tie, tie.th]
  obtain ⟨h1, h2⟩ := L.aT_win ⟨s, hs⟩
  have ha := (Lnk.sc_a_pos L.sc).le
  refine ⟨le_trans ha h1, le_trans h2 (le_of_eq ?_)⟩
  rw [mul_add, mul_one, mul_one_div]
end Formalism.L2.GlobalTheoryTheory.Loss
