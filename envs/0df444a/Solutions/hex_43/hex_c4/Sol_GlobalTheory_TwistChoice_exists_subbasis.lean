-- Prove2me | solution 1 for GlobalTheory.TwistChoice.exists_subbasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:33.794067+00:00
-- url     : https://prove2.me/submissions/71830453-0420-4d1d-b814-08c586625521

import Mathlib
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbedding
import Definitions.hex_b1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCharDescent
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open GlobalTheory GlobalTheory.TwistChoice
namespace GlobalTheory.TwistChoice
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (W ι : Type) [AddCommGroup W]
    [Module O W] (x : ι → W) (htf : ∀ (c : O) (w : W), c ≠ 0 → c • w = 0 → w = 0)
    (hfg : (Submodule.span O (Set.range x)).FG) :
    ∃ S : Finset ι, LinearIndependent O (fun a : S => x a) ∧
      Submodule.span O (x '' S) = Submodule.span O (Set.range x) := by
  classical
  set N := Submodule.span O (Set.range x) with hN
  have hex : ∃ n : ℕ, ∃ S : Finset ι, S.card = n ∧ Submodule.span O (x '' (S : Set ι)) = N := by
    obtain ⟨T, hT⟩ := hfg
    have hc : ∀ t : T, ∃ c : ι →₀ O, (c.sum fun i a => a • x i) = (t : W) := by
      intro t
      have ht : (t : W) ∈ N := by rw [← hT]; exact Submodule.subset_span t.2
      exact (Finsupp.mem_span_range_iff_exists_finsupp).mp ht
    choose c hc using hc
    refine ⟨_, Finset.univ.biUnion (fun t => (c t).support), rfl, le_antisymm ?_ ?_⟩
    · exact Submodule.span_mono (Set.image_subset_range _ _)
    · rw [← hT, Submodule.span_le]
      intro t ht
      rw [show t = ((c ⟨t, ht⟩).sum fun i a => a • x i) from (hc ⟨t, ht⟩).symm, Finsupp.sum]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨i, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, hi⟩), rfl⟩
  obtain ⟨S, hSc, hS⟩ := Nat.find_spec hex
  have hmin : ∀ S' : Finset ι, S'.card < S.card → Submodule.span O (x '' (S' : Set ι)) ≠ N := by
    intro S' hlt heq
    rw [hSc] at hlt
    exact Nat.find_min hex hlt ⟨S', rfl, heq⟩
  refine ⟨S, ?_, hS⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := hne
  obtain ⟨b, -, hb⟩ := Finset.exists_min_image Finset.univ (fun a => IsDiscreteValuationRing.addVal O (g a)) ⟨i, Finset.mem_univ _⟩
  have hb0 : g b ≠ 0 := by
    intro h0
    have := hb i (Finset.mem_univ _)
    rw [h0, (IsDiscreteValuationRing.addVal_eq_top_iff).mpr rfl, top_le_iff, IsDiscreteValuationRing.addVal_eq_top_iff] at this
    exact hi this
  have hd : ∀ a, ∃ d : O, g a = g b * d := fun a =>
    (IsDiscreteValuationRing.addVal_le_iff_dvd).mp (hb a (Finset.mem_univ _))
  choose d hd using hd
  have hsum : (∑ a, d a • x a) = 0 := by
    apply htf (g b) _ hb0
    rw [Finset.smul_sum]
    simp_rw [smul_smul, ← hd]
    exact hg
  have hdb : d b = 1 := by
    have h1 : g b * 1 = g b * d b := by rw [mul_one, ← hd]
    exact (mul_left_cancel₀ hb0 h1).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), hdb, one_smul] at hsum
  have hxb : x b ∈ Submodule.span O (x '' ((S.erase b : Finset ι) : Set ι)) := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    refine ⟨a, ?_, rfl⟩
    rw [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨a.2, fun h => (Finset.mem_erase.mp ha).1 (Subtype.ext h)⟩
  apply hmin (S.erase b) (Finset.card_erase_lt_of_mem b.2)
  apply le_antisymm
  · rw [← hS]
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
  · rw [← hS, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    by_cases hab : a = b
    · rw [hab]; exact hxb
    · exact Submodule.subset_span ⟨a, by simp [hab, ha], rfl⟩
end GlobalTheory.TwistChoice
