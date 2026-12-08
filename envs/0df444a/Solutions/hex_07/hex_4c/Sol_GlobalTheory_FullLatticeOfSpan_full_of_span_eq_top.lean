-- Prove2me | solution 1 for GlobalTheory.FullLatticeOfSpan.full_of_span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T05:41:48.410479+00:00
-- url     : https://prove2.me/submissions/e6454b24-1249-469a-b37c-9a10dfa63cc4

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_c9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPlaceCouplingIndexFiniteLevelStable
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_15.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FullOfSpanEqTop
import Theorems.hex_10.hex_76.Thm_GlobalTheory_FullLatticeOfSpan_exists_smul_mem
import Theorems.hex_1b.hex_5a.Thm_GlobalTheory_FullLatticeOfSpan_exists_nat_dvd
import Theorems.hex_5c.hex_68.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_hdx
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_25.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_exists_smul_mem
import Theorems.hex_2f.hex_82.Thm_Formalism_L2_Pj_FJ_exists_smul_mem
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_43.hex_c6.Thm_GlobalTheory_DualLat_exists_smul_mem
import Theorems.hex_1a.hex_bb.Thm_GlobalTheory_ExtensionResolution_exists_smul_mem
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_c8.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_exists_smul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_82.hex_1c.Thm_UpperTheory_Reformulated_B_LocalSituation_exists_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FullLatticeOfSpan
open NumberField
namespace GlobalTheory.FullLatticeOfSpan
theorem _root_.solution : ∀ {E : Type} [inst : Field E] [NumberField E] {n : ℕ}
    (N : Submodule (NumberField.RingOfIntegers E) (Formalism.L2.Col.Sp E n)),
    Submodule.span E (↑N : Set (Formalism.L2.Col.Sp E n)) = ⊤ → GlobalTheory.ThetaMove.Full N := by
  intro E _ _ n N hN x
  obtain ⟨d, hd, hdx⟩ := exists_smul_mem N (x := x) (by rw [hN]; trivial)
  obtain ⟨m, hm, c, hc⟩ := exists_nat_dvd d hd
  refine ⟨m, hm, ?_⟩
  rw [hc, mul_comm, mul_smul]
  exact N.smul_mem _ hdx
end GlobalTheory.FullLatticeOfSpan
