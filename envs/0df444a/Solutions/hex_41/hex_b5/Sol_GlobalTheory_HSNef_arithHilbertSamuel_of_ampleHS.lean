-- Prove2me | solution 1 for GlobalTheory.HSNef.arithHilbertSamuel_of_ampleHS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T14:06:42.036486+00:00
-- url     : https://prove2.me/submissions/0cf29527-0f1e-4252-8036-84c0a3b0af6e

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_43.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSmallSecHermitianLineBundleArithVarietyStatement
import Definitions.hex_15.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelLowerBoundSemiPosNefOnFibresStatement
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithNefVolumeUpperBoundStatement
import Definitions.hex_d4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelNefOfAmple
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_dc.hex_e6.Thm_GlobalTheory_AnValPh1_hX
import Theorems.hex_69.hex_8a.Thm_GlobalTheory_ArInt_nefFib_of_isNef
import Theorems.hex_b9.hex_71.Thm_GlobalTheory_BigTop_EvPt_of_forall
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_61.hex_cf.Thm_GlobalTheory_HermLB_Isometric_semiPos
import Theorems.hex_c7.hex_75.Thm_GlobalTheory_Published_SuccMinTransference_of_forall
import Theorems.hex_13.hex_6c.Thm_GlobalTheory_T_arithHilbertSamuel_lowerBound_semiPos_nefOnFibres
import Theorems.hex_b5.hex_8d.Thm_GlobalTheory_T_arith_nef_volume_upper_bound
import Theorems.hex_e5.hex_02.Thm_GlobalTheory_T_finite_smallSec_hermitian_line_bundle_arith_variety
import Theorems.hex_cd.hex_f8.Thm_GlobalTheory_Weight_StrictPos_semiPos
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
set_option autoImplicit false
open GlobalTheory GlobalTheory.HSNef
namespace GlobalTheory.HSNef
theorem _root_.solution :
    GlobalTheory.Published.ArCalc → AmpleHS → SemiPull → GlobalTheory.Published.ArithHilbertSamuel := by
  intro hC hA hS k _ X _ p D hX L N a hL ha
  refine ⟨Eventually.of_forall fun m => GlobalTheory.T.finite_smallSec_hermitian_line_bundle_arith_variety k X p D hX _, ?_⟩
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  filter_upwards [GlobalTheory.T.arith_nef_volume_upper_bound hC hA hS k X p D hX L N a hL ha c hc,
    GlobalTheory.T.arithHilbertSamuel_lowerBound_semiPos_nefOnFibres hC hA k X p D hX L N a (nefFib_of_isNef hL) hL.semiPos ha c hc] with m h1 h2
  have hm : ‖(m : ℝ) ^ (D + 1)‖ = (m : ℝ) ^ (D + 1) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [Real.norm_eq_abs, hm, abs_le]
  constructor <;> linarith
end GlobalTheory.HSNef
