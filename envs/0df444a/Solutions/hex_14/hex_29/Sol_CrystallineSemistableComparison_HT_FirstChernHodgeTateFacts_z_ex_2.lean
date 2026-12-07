-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts.z_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:32:06.665888+00:00
-- url     : https://prove2.me/submissions/cd9189d5-97eb-4be5-b6c7-8f03cbf68d4e

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_46.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LogarithmicDerivatives_CrystallineFirstChernExistsUnique
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_5f.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIsFirstChernTorsionFree
import Definitions.hex_a3.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstChernPullback
import Definitions.hex_2f.hex_0d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompat
import Theorems.hex_0e.hex_43.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_rep_of_closed
import Theorems.hex_00.hex_bb.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_dlog_sub
import Theorems.hex_ce.hex_b0.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_dlog_mem
import Theorems.hex_5d.hex_99.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_r_mem
import Theorems.hex_a5.hex_0d.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_zarT
import Theorems.hex_f4.hex_67.Thm_CrystallineSemistableComparison_Auxff_closed
import Theorems.hex_4b.hex_0d.Thm_CrystallineSemistableComparison_HT_rep_congr
import Theorems.hex_4e.hex_f5.Thm_GlobalTheory_CompanionTheory_CocCls_closed
import Theorems.hex_c3.hex_00.Thm_GlobalTheory_CompanionTheory_CrystallineFirstChernTorsionFree_dpow_vanish
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb GlobalTheory.CompanionTheory
open CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {I : Ideal A} (γ : DividedPowers I) {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of O)) (l s : ℕ) (𝒱 : Set X.Opens)
variable {γ q l s 𝒱}
namespace CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts
theorem _root_.solution {D : E.LineData X} (h : sSup 𝒱 = ⊤) (hs : s ≠ 0) (Λ : Lf γ q l s 𝒱 D) :
    ∃ z : HG (TS γ q l s {⊤}) 1 2, Pb.Rep (sFil (TS γ q l s 𝒱) ((1 : ℕ) : ℤ)) (sFil _ (((1 : ℕ) : ℤ) + 1)) (zz Λ) (resG 𝒱 1 2 z) := by
  have hz := CocCls.closed Λ (RingHom.id A) s fun T k hk x hx => CrystallineFirstChernTorsionFree.dpow_vanish T.property.1 k hk x hx
  obtain ⟨c, hc⟩ := rep_of_closed (sFil (TS γ q l s 𝒱) ((1 : ℕ) : ℤ)) (sFil _ (((1 : ℕ) : ℤ) + 1)) (Λ.coc (RingHom.id A) s) hz
    fun t => dlog_mem (t.obj (Fin.last 2)).obj.δ s (r_mem Λ t)
  obtain ⟨z, rfl⟩ := ((zarT h 2).1 _ _).2 c
  exact ⟨z, rep_congr (fun t => dlog_sub (t.obj (Fin.last 2)).obj.δ hs (r_mem Λ t)) hc⟩
end CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts
