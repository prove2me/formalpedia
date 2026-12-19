-- Prove2me | solution 1 for CarbonPricingTraffic.claim_5_1_multi_pollutant_minimal_weighted_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:51:49.203887+00:00
-- url     : https://prove2.me/submissions/651e7cca-b0f9-4598-8da0-ebc35d65e870

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cb.hex_15.Thm_CarbonPricingTraffic_section_4_3_strictly_monotone_equilibrium_map

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j) :
    let S : Set (J → ℝ) := {l | (∀ j, 0 ≤ l j) ∧
      ∀ x ∈ N.WE τ (Inst.constExt g0) l, N.Respects (Inst.constExt g0) B x}
    IsClosed S ∧
      (S.Nonempty → ∃ l ∈ S, ∀ l' ∈ S, ∑ j, w j * l j ≤ ∑ j, w j * l' j) := by
  intro S
  obtain ⟨⟨xf, hWE, hxc⟩, -⟩ :=
    section_4_3_strictly_monotone_equilibrium_map N τ hτ hsm g0
  have hS : S = {l | (∀ j, 0 ≤ l j) ∧ ∀ j, ∑ ip, g0 j ip * xf l ip ≤ B j} := by
    ext l
    simp only [S, Set.mem_ofPred_eq, hWE, Set.mem_singleton_iff, forall_eq]
    rfl
  have hcl : IsClosed S := by
    have e : {l : J → ℝ | (∀ j, 0 ≤ l j) ∧ ∀ j, ∑ ip, g0 j ip * xf l ip ≤ B j} =
        (⋂ j, {l : J → ℝ | 0 ≤ l j}) ∩ ⋂ j, {l : J → ℝ | ∑ ip, g0 j ip * xf l ip ≤ B j} := by
      ext l; simp
    rw [hS, e]
    apply IsClosed.inter
    · exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    · refine isClosed_iInter fun j => isClosed_le ?_ continuous_const
      exact continuous_finsetSum _ fun ip _ =>
        continuous_const.mul ((continuous_apply ip).comp hxc)
  refine ⟨hcl, ?_⟩
  rintro ⟨l0, hl0⟩
  set f : (J → ℝ) → ℝ := fun l => ∑ j, w j * l j with hf
  have hfc : Continuous f :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  set K : Set (J → ℝ) := S ∩ {l | f l ≤ f l0} with hK
  have hKsub : K ⊆ Set.Icc 0 (fun j => f l0 / w j) := by
    rintro l ⟨hlS, hlf⟩
    have hnn : ∀ j, 0 ≤ l j := hlS.1
    refine ⟨fun j => hnn j, fun j => ?_⟩
    rw [le_div_iff₀ (hw j)]
    have h1 : w j * l j ≤ f l := by
      simp only [hf]
      exact Finset.single_le_sum (f := fun k => w k * l k)
        (fun k _ => mul_nonneg (hw k).le (hnn k)) (Finset.mem_univ j)
    have : f l ≤ f l0 := hlf
    linarith [mul_comm (w j) (l j)]
  have hKc : IsCompact K :=
    (isCompact_Icc).of_isClosed_subset (hcl.inter (isClosed_le hfc continuous_const)) hKsub
  have hKne : K.Nonempty := ⟨l0, hl0, show f l0 ≤ f l0 from le_refl _⟩
  obtain ⟨ls, hlsK, hmin⟩ := hKc.exists_isMinOn hKne hfc.continuousOn
  refine ⟨ls, hlsK.1, fun l' hl' => ?_⟩
  by_cases h : f l' ≤ f l0
  · exact hmin ⟨hl', h⟩
  · have : f ls ≤ f l0 := hlsK.2
    show f ls ≤ f l'
    linarith
