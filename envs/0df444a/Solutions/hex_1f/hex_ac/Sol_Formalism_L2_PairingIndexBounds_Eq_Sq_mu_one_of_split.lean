-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Sq.mu_one_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:53:00.13442+00:00
-- url     : https://prove2.me/submissions/1ed70369-a863-4bab-8591-29c1275e55d8

import Mathlib
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_35.hex_e4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_MuOneOfSplit
import Theorems.hex_bf.hex_f5.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_sep
import Theorems.hex_9b.hex_90.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_reps_sum
import Theorems.hex_0e.hex_bc.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_char_sum
import Theorems.hex_38.hex_3f.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_relIdx_le_ne
import Theorems.hex_7d.hex_6c.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_mem_gGrp
import Theorems.hex_19.hex_03.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_altE_int
import Theorems.hex_d1.hex_5a.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_exp_int_one
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_05.hex_99.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_char_sum
import Theorems.hex_26.hex_87.Thm_Formalism_L2_Th1_H_psiQuadratic
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist
import Theorems.hex_4e.hex_ed.Thm_Formalism_L2_Th1_H_tripleEighth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Sq
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.PairingIndexBounds.Eq.Sq
theorem _root_.solution {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ A A' : AddSubgroup V}
    (hT : TripleData H α Λ₁ Λ₂ Λ₃) (hS : SplitTri H α Λ₁ Λ₂ Λ₃ A A')
    (hF : ∃ F ∈ fixedBy H α Λ₁, F ≠ 0) :
    ∃ S₂ S₃ : Finset V, IsReps Λ₁ Λ₂ S₂ ∧ IsReps Λ₂ Λ₃ S₃ ∧ tripleMu H α Λ₁ Λ₂ Λ₃ S₂ S₃ = 1 := by
  have hm₁ : ∀ x, x ∈ A → x ∈ A' → x ∈ Λ₁ := fun x h h' => (hS.meet x h h').1
  have hm₂ : ∀ x, x ∈ A → x ∈ A' → x ∈ Λ₂ := fun x h h' => (hS.meet x h h').2.1
  obtain ⟨R₂, hR₂⟩ := (repsExist V Λ₁ (Λ₂ ⊓ A) (relIdx_le_ne hT.i₁₂ inf_le_left)).1
  obtain ⟨R₂', hR₂'⟩ := (repsExist V Λ₁ (Λ₂ ⊓ A') (relIdx_le_ne hT.i₁₂ inf_le_left)).1
  obtain ⟨R₃, hR₃⟩ := (repsExist V Λ₂ (Λ₃ ⊓ A) (relIdx_le_ne hT.i₂₃ inf_le_left)).1
  obtain ⟨R₃', hR₃'⟩ := (repsExist V Λ₂ (Λ₃ ⊓ A') (relIdx_le_ne hT.i₂₃ inf_le_left)).1
  obtain ⟨hS₂, hi₂⟩ := reps_sum hm₁ hS.dec₁ hS.dec₂ hR₂ hR₂'
  obtain ⟨hS₃, hi₃⟩ := reps_sum hm₂ hS.dec₂ hS.dec₃ hR₃ hR₃'
  refine ⟨_, _, hS₂, hS₃, ?_⟩

  have hc : ∀ s₁ ∈ R₂, ∃ t : ℝ, 0 ≤ t ∧
      ∑ q₂ ∈ R₃', ∑ s₂ ∈ R₂', (if q₂ + s₂ ∈ Λ₁ then
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (altE H s₁ q₂ : ℂ)) else 0) = t := by
    intro s₁ hs₁
    have hs₁2 : s₁ ∈ Λ₂ := (AddSubgroup.mem_inf.1 (hR₂.1 _ hs₁)).1
    set χ : V → ℂ := fun p => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (altE H s₁ p : ℂ)) with hχ
    have inner : ∀ q₂ ∈ R₃', ∑ s₂ ∈ R₂', (if q₂ + s₂ ∈ Λ₁ then χ q₂ else 0) =
        if (∃ s₂ ∈ R₂', q₂ + s₂ ∈ Λ₁) then χ q₂ else 0 := by
      intro q₂ _
      by_cases hex : ∃ s₂ ∈ R₂', q₂ + s₂ ∈ Λ₁
      · obtain ⟨s, hs, hqs⟩ := hex
        rw [if_pos ⟨s, hs, hqs⟩, Finset.sum_eq_single_of_mem s hs, if_pos hqs]
        intro b hb hne
        rw [if_neg]
        intro hqb
        apply hne
        apply hR₂'.2.1 b hb s hs
        have e : b - s = (q₂ + b) - (q₂ + s) := by abel
        rw [e]; exact Λ₁.sub_mem hqb hqs
      · rw [if_neg hex]
        exact Finset.sum_eq_zero fun b hb => if_neg fun h => hex ⟨b, hb, h⟩
    rw [Finset.sum_congr rfl inner, ← Finset.sum_filter]
    refine char_sum (G := gGrp Λ₁ Λ₂ Λ₃ A') (K := Λ₂) ?_ ?_ ?_ χ ?_ ?_
    · intro x hx
      obtain ⟨hxR, s, hs, hxs⟩ := Finset.mem_filter.1 hx
      have hx3 := AddSubgroup.mem_inf.1 (hR₃'.1 _ hxR)
      have hs2 := AddSubgroup.mem_inf.1 (hR₂'.1 _ hs)
      exact ⟨hx3.1, hx3.2, s, hs2.1, hs2.2, hxs⟩
    · intro x hx y hy hxy
      exact hR₃'.2.1 x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hxy
    · intro y hy
      obtain ⟨hy3, hyA, s', hs'2, hs'A, hys⟩ := mem_gGrp.1 hy
      obtain ⟨x, hxR, hyx⟩ := hR₃'.2.2 y (AddSubgroup.mem_inf.2 ⟨hy3, hyA⟩)
      have hx3 := AddSubgroup.mem_inf.1 (hR₃'.1 _ hxR)
      refine ⟨x, Finset.mem_filter.2 ⟨hxR, ?_⟩, hyx⟩
      have hw2 : s' + (y - x) ∈ Λ₂ := Λ₂.add_mem hs'2 hyx
      have hwA : s' + (y - x) ∈ A' := A'.add_mem hs'A (A'.sub_mem hyA hx3.2)
      obtain ⟨s₂, hs₂, hws⟩ := hR₂'.2.2 _ (AddSubgroup.mem_inf.2 ⟨hw2, hwA⟩)
      refine ⟨s₂, hs₂, ?_⟩
      have e : x + s₂ = (y + s') - (s' + (y - x) - s₂) := by abel
      rw [e]; exact Λ₁.sub_mem hys hws
    · intro x y
      simp only [hχ]
      rw [← Complex.exp_add]
      congr 1
      simp only [altE, map_add, Complex.add_im]
      push_cast; ring
    · intro k hk
      obtain ⟨m, hm⟩ := altE_int hT.sd₂ hs₁2 hk
      simp only [hχ, hm]
      exact exp_int_one m
  choose! t ht0 ht using hc

  have hsum : tripleSum H α Λ₁ ((R₂ ×ˢ R₂').image fun p => p.1 + p.2) ((R₃ ×ˢ R₃').image fun p => p.1 + p.2) =
      ((∑ q₁ ∈ R₃, ∑ s₁ ∈ R₂, (if q₁ + s₁ ∈ Λ₁ then t s₁ else 0) : ℝ) : ℂ) := by
    unfold tripleSum
    rw [Finset.sum_image (fun p hp q hq h => hi₃ p hp q hq h)]
    rw [Finset.sum_congr rfl fun q _ => Finset.sum_image (fun p hp q hq h => hi₂ p hp q hq h)]
    have term : ∀ q ∈ R₃ ×ˢ R₃', ∀ s ∈ R₂ ×ˢ R₂',
        (if q.1 + q.2 + (s.1 + s.2) ∈ Λ₁ then psiT H α (q.1 + q.2) (s.1 + s.2) else 0) =
        (if q.1 + s.1 ∈ Λ₁ then (1 : ℂ) else 0) *
          (if q.2 + s.2 ∈ Λ₁ then Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (altE H s.1 q.2 : ℂ)) else 0) := by
      intro q hq s hs
      rw [Finset.mem_product] at hq hs
      have hq1 := AddSubgroup.mem_inf.1 (hR₃.1 _ hq.1)
      have hq2 := AddSubgroup.mem_inf.1 (hR₃'.1 _ hq.2)
      have hs1 := AddSubgroup.mem_inf.1 (hR₂.1 _ hs.1)
      have hs2 := AddSubgroup.mem_inf.1 (hR₂'.1 _ hs.2)
      have e : q.1 + q.2 + (s.1 + s.2) = (q.1 + s.1) + (q.2 + s.2) := by abel
      by_cases h1 : q.1 + s.1 ∈ Λ₁
      · by_cases h2 : q.2 + s.2 ∈ Λ₁
        · rw [if_pos (by rw [e]; exact Λ₁.add_mem h1 h2), if_pos h1, if_pos h2, one_mul]
          rw [(psiQuadratic V H α Λ₁ Λ₂ Λ₃ hT).1 q.1 hq1.1 s.1 hs1.1 h1 q.2 hq2.1 s.2 hs2.1 h2]
          rw [hS.isoA _ _ hq1.2 hs1.2 hq1.1 hs1.1 h1, hS.isoA' _ _ hq2.2 hs2.2 hq2.1 hs2.1 h2, one_mul, one_mul]
        · rw [if_neg h2, mul_zero, if_neg]
          intro h
          rw [e] at h
          exact h2 (sep hm₁ hS.dec₁ (A.add_mem hq1.2 hs1.2) (A'.add_mem hq2.2 hs2.2) h).2
      · rw [if_neg h1, zero_mul, if_neg]
        intro h
        rw [e] at h
        exact h1 (sep hm₁ hS.dec₁ (A.add_mem hq1.2 hs1.2) (A'.add_mem hq2.2 hs2.2) h).1
    rw [Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun s hs => term q hq s hs]
    simp only [Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
    split_ifs with h
    · simp only [one_mul]; exact ht s₁ hs₁
    · simp
  have hnn : 0 ≤ ∑ q₁ ∈ R₃, ∑ s₁ ∈ R₂, (if q₁ + s₁ ∈ Λ₁ then t s₁ else 0) :=
    Finset.sum_nonneg fun q₁ _ => Finset.sum_nonneg fun s₁ hs₁ => by
      split_ifs
      · exact ht0 s₁ hs₁
      · exact le_refl _
  set T := ∑ q₁ ∈ R₃, ∑ s₁ ∈ R₂, (if q₁ + s₁ ∈ Λ₁ then t s₁ else 0) with hT'
  set c : ℝ := Real.sqrt (relIdx Λ₁ Λ₃) / (Real.sqrt (relIdx Λ₁ Λ₂) * Real.sqrt (relIdx Λ₂ Λ₃)) with hc'
  have hc0 : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hmu : tripleMu H α Λ₁ Λ₂ Λ₃ ((R₂ ×ˢ R₂').image fun p => p.1 + p.2) ((R₃ ×ˢ R₃').image fun p => p.1 + p.2) =
      ((c * T : ℝ) : ℂ) := by
    unfold tripleMu
    rw [hsum, hc']; push_cast; ring
  have h8 := tripleEighth V H α Λ₁ Λ₂ Λ₃ hT hF _ _ hS₂ hS₃
  rw [hmu] at h8 ⊢
  have h8' : (c * T) ^ 8 = 1 := by exact_mod_cast h8
  rw [(pow_eq_one_iff_of_nonneg (mul_nonneg hc0 hnn) (by norm_num)).1 h8']
  simp
end Formalism.L2.PairingIndexBounds.Eq.Sq
