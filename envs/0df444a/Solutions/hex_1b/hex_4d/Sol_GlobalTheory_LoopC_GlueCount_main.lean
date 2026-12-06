-- Prove2me | solution 1 for GlobalTheory.LoopC.GlueCount.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:01:13.813455+00:00
-- url     : https://prove2.me/submissions/772b48b3-4a53-4b7c-99bc-de2ac6078e0b

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsForallHomEq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_4c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardGluedMiddleLatticesEqPowPrimeSubOne
import Theorems.hex_93.hex_31.Thm_GlobalTheory_LoopC_GlueCount_ncard_glued
import Theorems.hex_b2.hex_b5.Thm_GlobalTheory_LoopC_GlueCount_mem_Wb_iff
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3d.hex_9e.Thm_Formalism_MainNotions_hT_swap_zero
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_db.hex_20.Thm_GlobalTheory_Mass_CyclicGenus_cyc_of_equiv
import Theorems.hex_06.hex_6a.Thm_GlobalTheory_Mass_CyclicGenus_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_Mass_Hyperplane_main
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Mass_RowPerp_main
import Theorems.hex_9a.hex_e7.Thm_GlobalTheory_Mass_SplitOver_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_NormOneSplit_card_norm_classes
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GlueCount
open Formalism.HermitianLatticesTheory GlobalTheory.Mass.RowPerp
variable (D : D7)
namespace GlobalTheory.LoopC.GlueCount
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (F0 : Fb D u) (Λ : LatV D), (Tu D u).Prime → 3 ≤ Tu D u → SplitsCompletely (E := D.host.E) (Tu D u) → IsBase D u F0 → IsRowLat D F0 Λ → ∀ L' ∈ Formalism.HermitianLatticesTheory.genus (D.sp.X 0).hT (L0X D Λ (lf D F0)), (glueSet D u L').Finite ∧ (glueSet D u L').ncard = (Tu D u - 1) ^ D.R.f := by
  intro D u F0 Λ hp _ hs ⟨he, hz⟩ hΛ L' hL'
  have h := (GlobalTheory.Mass.RowPerp.main D u F0 he hz).2 Λ hΛ
  obtain ⟨⟨h1, h2⟩, ⟨e⟩⟩ := ((GlobalTheory.Mass.CyclicGenus.main D.host.E (D.sp.X 0).V (D.sp.X 0).hT D.sp.cm.cmUnram
    (D.sp.X 0).herm (D.sp.X 0).nondeg (Tu D u) hp hs).2 _ _ h.1 h.2).1 hL'
  have hm : 0 < D.R.m := lt_of_lt_of_le (by norm_num) D.R.two_le_m
  refine ncard_glued (h := (hS D).hT) (ι := D.sp.iXY 0) (z := D.zmOf u) (B := Wb D) (hS D).herm
    (D.sp.iXY_isom 0 hm) (D.sp.X 0).nondeg hp.ne_zero (hz ▸ F0.z_norm) (fun w => ?_)
    (mem_Wb_iff D u F0 hp.ne_zero he hz) h1 h2 (GlobalTheory.Mass.CyclicGenus.cyc_of_equiv e) _ fun c h3 h4 => ?_
  · refine Formalism.MainNotions.hT_swap_zero ?_
    rw [D7.zmOf, map_smul, D.sp.zm_orth, smul_zero]
  · rw [← (GlobalTheory.real_places_facts D).2.2.1]
    exact GlobalTheory.NormOneSplit.card_norm_classes D.host.F D.host.E D.sp.cm _ hp hs c h3 h4
end GlobalTheory.LoopC.GlueCount
