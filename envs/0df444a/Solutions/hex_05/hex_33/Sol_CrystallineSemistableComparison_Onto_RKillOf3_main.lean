-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.RKillOf3.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:59.960438+00:00
-- url     : https://prove2.me/submissions/2eb8828b-c24d-4844-b2fc-b894231978bf

import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_c0.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_ClsZeroOfNull
import Theorems.hex_f4.hex_82.Thm_CrystallineSemistableComparison_Onto_RKillOf3_rel_right
import Theorems.hex_ed.hex_d9.Thm_CrystallineSemistableComparison_Onto_RKillOf3_null_of_B
import Theorems.hex_64.hex_4a.Thm_CrystallineSemistableComparison_Onto_RKillOf3_cupC_heq
import Theorems.hex_38.hex_79.Thm_CrystallineSemistableComparison_Onto_RKillOf3_cls_zero_of_null
import Theorems.hex_19.hex_19.Thm_CrystallineSemistableComparison_Onto_RKillOf3_null_succ
import Theorems.hex_34.hex_a2.Thm_CrystallineSemistableComparison_Onto_RKillOf3_cupC_assoc
import Theorems.hex_0d.hex_cf.Thm_P2M_CrystallineSemistableComparison_Onto_RKillOf3_pullC_cupC__6e48a5fedc49
import Theorems.hex_db.hex_0f.Thm_CrystallineSemistableComparison_Onto_RKillOf3_pull_rel
import Theorems.hex_f4.hex_67.Thm_CrystallineSemistableComparison_Auxff_closed
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_4c.hex_61.Thm_CrystallineSemistableComparison_P_cup_cls
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.RKillOf3
open Pb HT CH
universe u v w
variable {K : Type} [Field K] {Z Y : Scheme.{0}}
namespace CrystallineSemistableComparison.Onto.RKillOf3
theorem _root_.solution (hS : SiteLaws) (hL : RelLift) (hI : RelInj) (hK : RelKill) (K : Type) [Field K] [CharZero K]
    (W Z Y : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of K)) [IsProper q] [Smooth q] (i : W ⟶ Z) (π : Y ⟶ Z) [IsProper π]
    (D : E.LineData Y) (d : ℕ) (hd : 0 < d) (hB : Nonempty (Blow q i π D d)) (e : Hdg (π ≫ q) 1 2)
    (he : IsDlogFirstChernClass (π ≫ q) D e) (a n a' n' A N : ℕ) (hA : a + a' = A) (hN : n + n' = N) (c : Hdg q a n) (y : Hdg q a' n')
    (hc : pullH π rfl a n c = 0 ∨ ∃ (a₀ n₀ : ℕ) (ha : 1 + a₀ = a) (hn : 2 + n₀ = n) (w : Hdg (π ≫ q) a₀ n₀),
      pullH π rfl a n c = cupH (π ≫ q) ha hn e w)
    (hy : pullH i rfl a' n' y = 0) : cupH q hA hN c y = 0 := by
  have : IsClosedImmersion i := hB.some.closed
  have : Mono i := inferInstance
  obtain ⟨z, hz, hzr, rfl⟩ := hL K W Z q i a' n' y hy
  obtain ⟨c₀, hc₀, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj _ n).1 c
  have hSZ := hS K W Z Z q i (𝟙 Z)
  have hSY := hS K (pullback i π) Y Y (π ≫ q) (pullback.snd i π) (𝟙 Y)
  obtain ⟨hΓ, eΓ⟩ := CrystallineSemistableComparison.P.cup_cls (grOk (smFun Z q) hA).pair hN c₀ z hc₀ hz
  refine eΓ.trans (cls_zero_of_null (Q := On q i) N _ hΓ ?_)
  refine hI K W Z Y q i π D d hd hB A N _ hΓ (rel_right _ hSZ.2.1 _ _ hzr) ?_
  have ep : pullC π rfl A N (cupC q hA hN c₀ z) = cupC (π ≫ q) hA hN (pullC π rfl a n c₀) (pullC π rfl a' n' z) :=
    pullC_cupC' π rfl hA hN c₀ z
  change RelNull (G (π ≫ q) A) (On (π ≫ q) (pullback.snd i π)) N (pullC π rfl A N (cupC q hA hN c₀ z))
  rw [ep]
  have hz' : CH.d (G (π ≫ q) a') n' (pullC π rfl a' n' z) = 0 := by
    rw [show CH.d (G (π ≫ q) a') n' (pullC π rfl a' n' z) = pullC π rfl a' (n' + 1) (CH.d (G q a') n' z) from
      (morG π rfl a').d_pullC n' z, hz, map_zero]
  have hzr' := pull_rel hS q i π hzr
  have hpc : CH.d (G (π ≫ q) a) n (pullC π rfl a n c₀) = 0 := by
    rw [show CH.d (G (π ≫ q) a) n (pullC π rfl a n c₀) = pullC π rfl a (n + 1) (CH.d (G q a) n c₀) from
      (morG π rfl a).d_pullC n c₀, hc₀, map_zero]
  have epc : pullH π rfl a n ((CH.cx (G q a)).cls c₀ hc₀) = (CH.cx (G (π ≫ q) a)).cls (pullC π rfl a n c₀) hpc := rfl
  rcases N with _ | N'
  · obtain rfl : n = 0 := by omega
    obtain rfl : n' = 0 := by omega
    rcases hc with hc | ⟨a₀, n₀, ha, hn, w, -⟩
    · rw [epc] at hc
      have h0 : pullC π rfl a 0 c₀ = 0 :=
        (Submodule.mem_bot K).1 (((CrystallineSemistableComparison.P.cls_surj _ 0).2.1 _ hpc).1 hc)
      show cupC (π ≫ q) hA hN (pullC π rfl a 0 c₀) (pullC π rfl a' 0 z) = 0
      rw [h0, map_zero, LinearMap.zero_apply]
    · omega
  · rcases hc with hc | ⟨a₀, n₀, ha, hn, w, hw⟩
    · rw [epc] at hc
      exact null_of_B _ hSY.2.1 hN _ (((CrystallineSemistableComparison.P.cls_surj _ n).2.1 _ hpc).1 hc) hz' hzr'
    · subst ha
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨1 + n₀, by omega⟩
      have hA' : 1 + (a₀ + a') = A := by omega
      subst hA'
      obtain ⟨r, hr, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj _ 2).1 e
      obtain ⟨w₀, hw₀, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj _ n₀).1 w
      obtain ⟨hrw, erw⟩ := CrystallineSemistableComparison.P.cup_cls (grOk (smFun Y (π ≫ q)) (rfl : 1 + a₀ = 1 + a₀)).pair hn r w₀ hr hw₀
      rw [epc] at hw
      have hdiff := ((CrystallineSemistableComparison.P.cls_surj _ (m + 1)).2.2.1 _ _ hpc hrw).1 (hw.trans erw)
      obtain ⟨b₁, hb₁r, hb₁⟩ := null_of_B _ hSY.2.1 hN _ hdiff hz' hzr'
      obtain ⟨hX, -⟩ := CrystallineSemistableComparison.P.cup_cls (grOk (smFun Y (π ≫ q)) (rfl : a₀ + a' = a₀ + a')).pair
        (rfl : n₀ + n' = n₀ + n') w₀ (pullC π rfl a' n' z) hw₀ hz'
      have hXr := rel_right (grOk (smFun Y (π ≫ q)) (rfl : a₀ + a' = a₀ + a')).pair hSY.2.1
        (rfl : n₀ + n' = n₀ + n') w₀ hzr'
      have hk := hK K W Z Y q i π D d hd hB r hr he (a₀ + a') (n₀ + n') _ hX hXr
      obtain ⟨b₂, hb₂r, hb₂⟩ := null_succ (by omega : 2 + (n₀ + n') = N' + 1) _
        ((grOk (smFun Y (π ≫ q)) (rfl : 1 + (a₀ + a') = 1 + (a₀ + a'))).pair.cupC (p := 2) (q := n₀ + n')
          (by omega) r ((grOk (smFun Y (π ≫ q)) (rfl : a₀ + a' = a₀ + a')).pair.cupC rfl w₀ (pullC π rfl a' n' z)))
        (cupC_heq _ (by omega) _ _ _ _) hk
      refine ⟨b₁ + b₂, add_mem hb₁r hb₂r, ?_⟩
      rw [map_add, hb₁, hb₂]
      have ea := cupC_assoc (grOk (smFun Y (π ≫ q)) (rfl : 1 + a₀ = 1 + a₀))
        (grOk (smFun Y (π ≫ q)) hA) (grOk (smFun Y (π ≫ q)) (rfl : a₀ + a' = a₀ + a'))
        (grOk (smFun Y (π ≫ q)) (rfl : 1 + (a₀ + a') = 1 + (a₀ + a'))) hn hN (rfl : n₀ + n' = n₀ + n') (by omega)
        r w₀ (pullC π rfl a' n' z)
      show _ + _ = cupC (π ≫ q) hA hN (pullC π rfl (1 + a₀) (m + 1) c₀) (pullC π rfl a' n' z)
      conv_rhs => rw [show pullC π rfl (1 + a₀) (m + 1) c₀ =
        (pullC π rfl (1 + a₀) (m + 1) c₀ - cupC (π ≫ q) rfl hn r w₀) + cupC (π ≫ q) rfl hn r w₀ by abel]
      rw [map_add, LinearMap.add_apply]
      exact congrArg₂ (· + ·) rfl ea.symm
end CrystallineSemistableComparison.Onto.RKillOf3
