-- Prove2me | solution 1 for PI.PoleLengthCount.pole_length_assemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:54:20.621148+00:00
-- url     : https://prove2.me/submissions/e363fa18-b2c4-4b38-aadc-09d033988c7b

import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
import Definitions.hex_b9.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_FiltOk
import Definitions.hex_74.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Assemble
import Theorems.hex_14.hex_b0.Thm_PI_PoleLengthCount_exists_coef
import Theorems.hex_39.hex_ac.Thm_PI_PoleLengthCount_psiF_lt
import Theorems.hex_d1.hex_ea.Thm_PI_PoleLengthCount_taylorRead
import Theorems.hex_6d.hex_38.Thm_PI_PoleLengthCount_ordV_shift
import Theorems.hex_7d.hex_ee.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isDVRAt_of_curve
import Theorems.hex_15.hex_32.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isUnif_of_curve
import Theorems.hex_b2.hex_1d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_ballO_iff
import Theorems.hex_0e.hex_3e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_prod_sfr_mem
import Theorems.hex_70.hex_8a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_reduction_eq_zero_iff_mem_ideal_smul
import Theorems.hex_43.hex_1c.Thm_PI_PoleLengthCount_good_of_mem_AAp
import Theorems.hex_32.hex_59.Thm_PI_PoleLengthCount_image_filtration_decreasing
import Theorems.hex_2e.hex_06.Thm_PI_PoleLengthCount_le_ordA_smul_OsK
import Theorems.hex_91.hex_b9.Thm_PI_PoleLengthCount_le_ordA_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace PI.PoleLengthCount
theorem _root_.solution : Assemble := by
  intro D B P j X ka wL wF G la Q S CRm T e c hOk hw hL _ _ hE3 hE4 hE5 _ hE7
  have hC := hOk.2.1
  have : ∀ ζ : PtsG G la, IsDVRAt ζ := isDVRAt_of_curve Q hC
  have hU := isUnif_of_curve Q hC
  obtain ⟨u, hu, hs, ho⟩ := hE3
  choose a ha1 ha2 using exists_coef Q hC u hs ho
  refine ⟨psiF G la a T, ?_, ?_, ?_⟩
  · intro k z hz0
    by_cases hk : k < a0 D j T
    · obtain ⟨x, hx, hxz⟩ := exists_of_mem_Fk G la z.2
      rw [psiF_lt G la a hk z x hxz] at hz0
      obtain ⟨cf, r, hr, hxe⟩ := hE4 k x hx
      have hc : ∀ α, toA0K X la G.w wF (cf α) = 0 := fun α => by
        rw [← taylorRead G la hE5 u hu k (a k) (ha2 k) cf r hr α, ← hxe, hz0]
        rfl
      have hx' : x ∈ Jid X la G.w ^ (k + 1) • (⊤ : Submodule ↥(Frac0 X la G.w) ↥(HK X la G.w wF)) := by
        rw [hxe]
        refine Submodule.add_mem _ (Submodule.sum_mem _ fun α _ => ?_) hr
        have h1 : yPow X la G.w α.1 ∈ Jid X la G.w ^ k := by
          have := prod_sfr_mem X la G.w α.1
          rwa [mon_sum] at this
        have h2 : cf α ∈ Jid X la G.w • (⊤ : Submodule ↥(Frac0 X la G.w) ↥(HK X la G.w wF)) :=
          (reduction_eq_zero_iff_mem_ideal_smul X la G.w wF _).1 (hc α)
        rw [pow_succ, Submodule.mul_smul]
        exact Submodule.smul_mem_smul h1 h2
      rw [← hxz]
      exact Submodule.subset_span ⟨x, hx', rfl⟩
    · have h0 : (z : WK X la G.w wF (a0 D j T)) ∈ Fk G la T (a0 D j T) :=
        (image_filtration_decreasing G la T).1 (by omega) z.2
      rw [(image_filtration_decreasing G la T).2.2, Submodule.mem_bot] at h0
      rw [h0]
      exact Submodule.zero_mem _
  · intro k hk
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, -, hxz⟩ := exists_of_mem_Fk G la z.2
    have hg := good_of_mem_AAp hC (m := Q.mm S T e) (by omega) hz x hxz
    rw [psiF_lt G la a hk z x hxz]
    unfold Pk
    rw [Submodule.mem_pi]
    intro α _
    rw [mem_ballO_iff _ hU hC.2.2]
    intro ζ
    have key : ((-(Q.mm S T e ζ : ℤ) : ℤ) : WithTop ℤ) ≤ Q.ordA ζ (psiRaw G la (a k) k x α) :=
      le_ordA_sum Q hC ζ _ _ _ fun col _ => le_ordA_smul_OsK Q hC ζ _ (ha1 k col ζ) _ _
        (hg _ (by rw [colIdx_mon col α]; omega) ζ)
    exact ordV_shift _ _ _ key
  · intro k hk b hb
    unfold Qk at hb
    rw [Submodule.mem_pi] at hb
    choose x hx1 hx2 using fun α => hL (b α) (hb α (Set.mem_univ _))
    set Xs : ↥(HK X la G.w wF) := ∑ α, yPow X la G.w α.1 • x α with hXs
    have hX : Xs ∈ Jid X la G.w ^ k • (⊤ : Submodule ↥(Frac0 X la G.w) ↥(HK X la G.w wF)) := by
      refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
      have := prod_sfr_mem X la G.w α.1
      rwa [mon_sum] at this
    have hXA : toWK X la G.w wF (a0 D j T) Xs ∈ Q.AA T := by
      rw [hXs, map_sum]
      exact Submodule.sum_mem _ fun α _ => hE7 (x α) α.1 (hx2 α)
    refine ⟨⟨_, Submodule.subset_span ⟨Xs, hX, rfl⟩⟩, hXA, ?_⟩
    rw [psiF_lt G la a hk _ Xs rfl]
    funext α'
    have := taylorRead G la hE5 u hu k (a k) (ha2 k) x 0 (Submodule.zero_mem _) α'
    rw [add_zero] at this
    rw [this, hx1]
end PI.PoleLengthCount
