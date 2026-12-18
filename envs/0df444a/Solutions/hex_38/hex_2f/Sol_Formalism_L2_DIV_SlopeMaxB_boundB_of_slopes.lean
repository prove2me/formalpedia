-- Prove2me | solution 1 for Formalism.L2.DIV.SlopeMaxB.boundB_of_slopes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T21:49:31.51122+00:00
-- url     : https://prove2.me/submissions/c2566142-fcfc-4f2f-958e-7a631798fd83

import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_3d.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_UniformSizeBoundOfOpenFamily
import Definitions.hex_69.hex_d6.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_HeightBoundOfComponentBounds
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_0b.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfBranchIdentitiesAndMultiplicity
import Definitions.hex_0e.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PStmtFree
import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_ae.hex_78.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_ValueBounds_SlopeMaxB
import Theorems.hex_a0.hex_51.Thm_Formalism_L2_DIV_SlopeMaxB_muMax_le_pol
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_bc.hex_3a.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_sizes
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_50.hex_96.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_Model_sizes
import Theorems.hex_b8.hex_f4.Thm_Formalism_MainNotions_BesselShellMomentBounds_sizes
import Theorems.hex_44.hex_09.Thm_Formalism_MainNotions_DIV_Proofs_bPol_le
import Theorems.hex_dc.hex_e2.Thm_Formalism_MainNotions_DIV_Proofs_cOut_headD
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.SlopeMaxB
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
namespace Formalism.L2.DIV.SlopeMaxB
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hT : TuSize Fm) (h : LocalQuadraticParts.SlopesFamily Fm) : BoundB Fm EbMu := by
  obtain ⟨C, xa, h⟩ := h
  obtain ⟨xt, hT⟩ := hT
  refine ⟨max (max xa xt) (max 9 (|C| * (12 + 2 * |Fm.CTu|))), fun x hx hx1 i u => ?_⟩
  have ga : xa ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have gt : xt ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have g9 : max 9 (|C| * (12 + 2 * |Fm.CTu|)) ≤ x := le_trans (le_max_right _ _) hx
  have hsc : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have hCt : (Fm.L x i).Ct = Fm.Ct := Fm.Ct_eq x i
  have h1 := muMax_le_pol (Fm.L x i) (Fm.sizes x hx1 i) C Fm.CTu (hT x gt i).2 (h x ga i) u
  have h2 := bPol_le (Fm.sizes x hx1 i) (|C| * (12 + 2 * |Fm.CTu|)) 4 (by rw [hsc]; exact g9)
  have hE : EbMu Fm.cOut = ((4 : ℕ) : ℝ) * (max (Fm.L x i).Ct 5 + 3) + 1 := by
    unfold EbMu; rw [cOut_headD, hCt]; norm_num
  rw [hE]
  exact h1.trans h2
end Formalism.L2.DIV.SlopeMaxB
