-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.xw_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:31:49.414388+00:00
-- url     : https://prove2.me/submissions/08091614-1473-4421-a94e-7b376ce92b55

import Definitions.hex_e4.hex_59.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_NilpotentSubgroupRepresentation
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_b1.hex_ad.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_SecondOrderExpAtInfinitePlace
import Theorems.hex_2f.hex_f9.Thm_CompanionTheory_D_gk_RF_hf_smul_leftC
import Theorems.hex_31.hex_88.Thm_CompanionTheory_D_gk_RF_mat_extC
import Theorems.hex_14.hex_6c.Thm_CompanionTheory_D_gk_RF_xw_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Topology
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows
variable {K : Type} [Field K] [StarRing K] {n : ℕ} (J : Matrix (Fin n) (Fin n) K)
namespace CompanionTheory.D.gk.RF
theorem _root_.solution (w b : Fin n → K) (k : ℕ) : xw J w ((k : K) • b) = (k : K) • xw J w b :=
  mat_extC fun z => by
    rw [smul_mulVec, xw_mulVec, xw_mulVec, hf_smul_leftC, star_natCast, smul_sub, smul_smul, smul_smul, smul_smul,
      mul_comm (hf J w z)]
end CompanionTheory.D.gk.RF
