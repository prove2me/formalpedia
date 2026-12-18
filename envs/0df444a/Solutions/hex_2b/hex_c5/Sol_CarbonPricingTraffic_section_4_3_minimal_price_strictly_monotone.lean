-- Prove2me | solution 1 for CarbonPricingTraffic.section_4_3_minimal_price_strictly_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:07:10.674767+00:00
-- url     : https://prove2.me/submissions/c4190f64-34c2-4fd4-9f21-7725bbe7cf57

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs
import Theorems.hex_cb.hex_15.Thm_CarbonPricingTraffic_section_4_3_strictly_monotone_equilibrium_map

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g1 : N.Path → ℝ) (B t₀ : ℝ) (ht₀ : 0 ≤ t₀) (hB : ∃ x ∈ N.WE1 τ g1 t₀, N.G1 g1 x ≤ B) :
    ∃ ts : ℝ, 0 ≤ ts ∧ ts ≤ t₀ ∧
      (∀ t, ts ≤ t → ∀ x ∈ N.WE1 τ g1 t, N.G1 g1 x ≤ B) ∧
      (∀ t, 0 ≤ t → t < ts → ∀ x ∈ N.WE1 τ g1 t, B < N.G1 g1 x) ∧
      (0 < ts → ∀ x ∈ N.WE1 τ g1 ts, N.G1 g1 x = B) := by
  obtain ⟨xf, hWE, hxf⟩ :=
    (section_4_3_strictly_monotone_equilibrium_map N τ hτ hsm (fun (_ : Unit) => g1)).1
  have hW : ∀ t : ℝ, N.WE1 τ g1 t = {xf (fun _ => t)} := fun t => hWE (fun _ => t)
  have hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp
    · exact (hsm x hx y hy hxy).le
  have hmono : ∀ s₁ s₂ : ℝ, s₁ < s₂ → ∀ x₁ ∈ N.WE1 τ g1 s₁, ∀ x₂ ∈ N.WE1 τ g1 s₂,
      N.G1 g1 x₂ ≤ N.G1 g1 x₁ := by
    intro s₁ s₂ hs x₁ hx₁ x₂ hx₂
    exact (lemma_4_1_monotone_costs N τ hmon (fun (_ : Unit) => g1) (fun _ => s₁) (fun _ => s₂)
      x₁ x₂ hx₁ hx₂).2.2 () (fun k hk => absurd rfl hk) hs
  set h : ℝ → ℝ := fun t => N.G1 g1 (xf (fun _ => t)) with hh
  have hmem : ∀ t, xf (fun _ => t) ∈ N.WE1 τ g1 t := fun t => by rw [hW]; rfl
  have hval : ∀ t, ∀ x ∈ N.WE1 τ g1 t, N.G1 g1 x = h t := by
    intro t x hx; rw [hW] at hx; rw [hx]
  have hcont : Continuous h := by
    have hc1 : Continuous fun t : ℝ => xf (fun _ : Unit => t) :=
      hxf.comp (continuous_pi fun _ => continuous_id)
    have hc2 : Continuous fun y : N.Flow => N.G1 g1 y := by
      unfold Inst.G1; fun_prop
    exact hc2.comp hc1
  set S : Set ℝ := Set.Icc 0 t₀ ∩ {t | h t ≤ B} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_le hcont continuous_const)
  have ht₀S : t₀ ∈ S := by
    obtain ⟨x, hx, hxB⟩ := hB
    exact ⟨⟨ht₀, le_rfl⟩, show h t₀ ≤ B by rw [← hval t₀ x hx]; exact hxB⟩
  have hSne : S.Nonempty := ⟨t₀, ht₀S⟩
  have hts := hSc.sInf_mem hSne
  have hbdd : BddBelow S := hSc.bddBelow
  set ts := sInf S with hts_def
  have below : ∀ t, 0 ≤ t → t < ts → B < h t := by
    intro t ht0 hlt
    by_contra hcon
    push Not at hcon
    have htS : t ∈ S := ⟨⟨ht0, le_trans hlt.le hts.1.2⟩, hcon⟩
    exact absurd (csInf_le hbdd htS) (not_le.2 hlt)
  refine ⟨ts, hts.1.1, hts.1.2, ?_, ?_, ?_⟩
  · intro t ht x hx
    rcases ht.lt_or_eq with hlt | heq
    · exact le_trans (hmono ts t hlt _ (hmem ts) x hx) (by rw [hval ts _ (hmem ts)]; exact hts.2)
    · subst heq; rw [hval ts x hx]; exact hts.2
  · intro t ht0 hlt x hx
    rw [hval t x hx]; exact below t ht0 hlt
  · intro hpos x hx
    rw [hval ts x hx]
    refine le_antisymm hts.2 ?_
    have hsub : Set.Ico 0 ts ⊆ {t | B ≤ h t} := fun t ht => (below t ht.1 ht.2).le
    have hcl : closure (Set.Ico 0 ts) ⊆ {t | B ≤ h t} :=
      closure_minimal hsub (isClosed_le continuous_const hcont)
    rw [closure_Ico hpos.ne] at hcl
    exact hcl ⟨hpos.le, le_rfl⟩
