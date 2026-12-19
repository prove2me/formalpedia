-- Prove2me | solution 1 for GlobalTheory.ThetaRegularityConstant.exists_ch2Const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T16:06:29.161582+00:00
-- url     : https://prove2.me/submissions/d74ff554-43c3-4918-af69-dbce8f949e7e

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_85.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaChernClassBoundStatement
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaChernClassBaseChangeStatement
import Definitions.hex_61.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeRegularCoverPullbackStatement
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularCoverDegreeOmegaStatement
import Definitions.hex_67.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Ch2ConstantExists
import Theorems.hex_e8.hex_90.Thm_GlobalTheory_ThetaRegularityConstant_uniform
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_68.hex_49.Thm_GlobalTheory_Mean4O_Cover_deg_pos
import Theorems.hex_62.hex_5a.Thm_GlobalTheory_ProjVar_Var_ample_deg_pos
import Theorems.hex_4a.hex_7a.Thm_GlobalTheory_RegCover_deg_pos
import Theorems.hex_d2.hex_27.Thm_GlobalTheory_T_abelian_scheme_regular_cover_pullback
import Theorems.hex_47.hex_a7.Thm_GlobalTheory_T_regular_cover_degree_omega
import Theorems.hex_f7.hex_c7.Thm_GlobalTheory_T_theta_chern_class_base_change
import Theorems.hex_21.hex_4f.Thm_GlobalTheory_T_theta_chern_class_bound
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open GlobalTheory GlobalTheory.ThetaRegularityConstant
namespace GlobalTheory.ThetaRegularityConstant
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.Published.RegularAlteration → GlobalTheory.Published.ArithRiemannRoch →
    ∃ r, GlobalTheory.CovTest.Ch2Const r := by
  intro h2 hRA hARR
  obtain ⟨r, hr⟩ := uniform ((GlobalTheory.T.theta_chern_class_bound · hRA) h2 hARR) (GlobalTheory.T.theta_chern_class_base_change h2 hRA)
  refine ⟨r, fun k _ X p _ hX P => ?_⟩
  obtain ⟨C, P', φ, hpull, hg, hth⟩ := GlobalTheory.T.abelian_scheme_regular_cover_pullback h2 hRA k X p hX P
  have e := hr P'.g k C.Y (C.ρ ≫ p) C.reg P' rfl hth
  obtain ⟨hdeg, hdesc⟩ := GlobalTheory.T.regular_cover_degree_omega h2 hRA k X p hX P C P' φ hpull
  have h := hdesc _ e
  have hd : (C.deg : ℝ) ≠ 0 := Nat.cast_ne_zero.2 C.deg_pos.ne'
  convert h using 1
  rw [hdeg]
  push_cast
  field_simp
end GlobalTheory.ThetaRegularityConstant
