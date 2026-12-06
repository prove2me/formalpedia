-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.CoB.sqC_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:38:20.203743+00:00
-- url     : https://prove2.me/submissions/a040feb9-2018-4b53-9fa6-7c2a66bb4034

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_70.hex_64.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_OneTmul
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_d1.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Definitions.hex_fe.hex_31.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_DiffMem
import Theorems.hex_88.hex_74.Thm_CrystallineSemistableComparison_HT_CoB_diff_mem
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext
import Theorems.hex_dc.hex_c0.Thm_GlobalTheory_CompanionTheory_KFin_sq_surj
import Theorems.hex_b4.hex_83.Thm_GlobalTheory_CompanionTheory_NlZar_sq_surj
import Theorems.hex_97.hex_5e.Thm_GlobalTheory_CompanionTheory_PDMap_fil_mul_le
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
open CrystallineSemistableComparison.HT.CoB
variable {K B : Type} [Field K] [CommRing B] [Algebra K B] {I : Ideal B} (γ : DividedPowers I) {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of K))
namespace CrystallineSemistableComparison.HT.CoB
theorem _root_.solution (s : ℕ) {t : B} (ht : t ∈ I) {a r : ℕ} (har : a ≤ r) (j : ℕ) (c b : B) (hc : c - b * t ^ (r - a) ∈ pdP γ (r - a + 1))
    (ha : (smO γ q 1 s {⊤}).LeC c (sFil _ (a : ℤ)) (sFil _ (r : ℤ)))
    (hb : (smO γ q 1 s {⊤}).LeC c (sFil _ ((a : ℤ) + 1)) (sFil _ ((r : ℤ) + 1))) (y : Hdg q a j) :
    ((smO γ q 1 s {⊤}).sqC c ha hb).pull j (resH q (TO q 1 s {⊤}) a j y) = b • muG γ q (TS γ q 1 s {⊤}) ht a r j y := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))).trans (Submodule.Quotient.mk_smul _ _ _)
  obtain ⟨x, hx, e⟩ := sq_surj _ _ (z.1 (σ ⋙ (kS γ q (TS γ q 1 s {⊤})).G))
  refine Subtype.ext ?_
  change (smO γ q 1 s {⊤}).qC c hb _ (show sqM _ _ _ from z.1 (σ ⋙ (kS γ q (TS γ q 1 s {⊤})).G)).1 =
    b • (kS γ q (TS γ q 1 s {⊤})).qC (t ^ (r - a)) (b := thFil _ ((a : ℤ) + 1)) (b' := sFil _ ((r : ℤ) + 1))
    (fun T _ hx => fil_mul_le (b := nlBase B I γ 0) ht (r := a + 1) (r' := r + 1) (by omega) T.obj hx) _
    (show sqM _ _ _ from z.1 (σ ⋙ (kS γ q (TS γ q 1 s {⊤})).G)).1
  rw [← e]
  exact Ideal.Quotient.eq.2 (diff_mem (σ.obj (Fin.last j)).obj.δ (σ.obj (Fin.last j)).obj.i (σ.obj (Fin.last j)).obj.compat har hc x hx)
end CrystallineSemistableComparison.HT.CoB
