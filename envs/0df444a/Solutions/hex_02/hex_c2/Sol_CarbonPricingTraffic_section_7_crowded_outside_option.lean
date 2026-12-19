-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_crowded_outside_option
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:02:17.978909+00:00
-- url     : https://prove2.me/submissions/16791986-75ef-4365-b0a6-bca80f865550

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_6b.hex_c4.Thm_CarbonPricingTraffic_section_1_2_smith_monotone
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ {x | ∀ ip, 0 ≤ x ip})
    (hmon : ∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) →
      0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (o : N.I → ℝ → ℝ) (ho : ∀ i, Continuous (o i)) (homon : ∀ i, Monotone (o i))
    (g0 : J → N.Path → ℝ) :
    let N' : Inst := { I := N.I, P := fun i => Option (N.P i), d := N.d, d_pos := N.d_pos }
    let road : N'.Flow → N.Flow := fun x ip => x ⟨ip.1, some ip.2⟩
    let τ' : N'.Flow → N'.Flow := fun x ip =>
      Option.elim (ip.2 : Option (N.P ip.1)) (o ip.1 (x ⟨ip.1, none⟩))
        (fun p => τ (road x) ⟨ip.1, p⟩)
    let g' : J → N'.Path → ℝ := fun j ip =>
      Option.elim (ip.2 : Option (N.P ip.1)) 0 (fun p => g0 j ⟨ip.1, p⟩)
    (∀ x ∈ N'.feasible, ∀ y ∈ N'.feasible, 0 ≤ ∑ ip, (τ' x ip - τ' y ip) * (x ip - y ip)) ∧
    (∀ l : J → ℝ, (N'.WE τ' (Inst.constExt g') l).Nonempty ∧
      Convex ℝ (N'.WE τ' (Inst.constExt g') l) ∧ IsCompact (N'.WE τ' (Inst.constExt g') l)) ∧
    ((∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) → x ≠ y →
        0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) →
      ∀ l : J → ℝ, ∃! x, x ∈ N'.WE τ' (Inst.constExt g') l) ∧
    ∀ (l₁ l₂ : J → ℝ) (j : J) (x₁ x₂ : N'.Flow),
      x₁ ∈ N'.WE τ' (Inst.constExt g') l₁ → x₂ ∈ N'.WE τ' (Inst.constExt g') l₂ →
      (∀ k, k ≠ j → l₁ k = l₂ k) → l₁ j < l₂ j →
      Inst.totalExt (Inst.constExt g') j x₂ ≤ Inst.totalExt (Inst.constExt g') j x₁ := by
  intro N' road τ' g'
  have hroad : Continuous road := continuous_pi fun ip => continuous_apply _
  have hroad0 : ∀ x ∈ N'.feasible, ∀ ip, 0 ≤ road x ip := fun x hx ip => hx.1 ⟨ip.1, some ip.2⟩
  have hc : ContinuousOn τ' N'.feasible := by
    refine continuousOn_pi.2 fun ip => ?_
    rcases ip with ⟨i, _ | p⟩
    · exact ((ho i).comp (continuous_apply (⟨i, none⟩ : N'.Path))).continuousOn
    · have hm : Set.MapsTo road N'.feasible {x | ∀ ip, 0 ≤ x ip} := hroad0
      exact (continuous_apply (⟨i, p⟩ : N.Path)).comp_continuousOn (hτ.comp hroad.continuousOn hm)
  have hsplit : ∀ f : N'.Path → ℝ,
      ∑ ip, f ip = ∑ i, f ⟨i, none⟩ + ∑ ip : N.Path, f ⟨ip.1, some ip.2⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_sigma (fun ip : N.Path => f ⟨ip.1, some ip.2⟩),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Fintype.sum_option (fun p : Option (N.P i) => f ⟨i, p⟩)
  have hpair : ∀ x y : N'.Flow, ∑ ip, (τ' x ip - τ' y ip) * (x ip - y ip) =
      ∑ i, (o i (x ⟨i, none⟩) - o i (y ⟨i, none⟩)) * (x ⟨i, none⟩ - y ⟨i, none⟩) +
      ∑ ip, (τ (road x) ip - τ (road y) ip) * (road x ip - road y ip) := by
    intro x y
    rw [hsplit]
    rfl
  have hout : ∀ x y : N'.Flow,
      0 ≤ ∑ i, (o i (x ⟨i, none⟩) - o i (y ⟨i, none⟩)) * (x ⟨i, none⟩ - y ⟨i, none⟩) := by
    intro x y
    refine Finset.sum_nonneg fun i _ => ?_
    rcases le_total (x ⟨i, none⟩) (y ⟨i, none⟩) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [homon i h]) (by linarith)
    · exact mul_nonneg (by linarith [homon i h]) (by linarith)
  have hshift : ∀ (l : J → ℝ) (x y : N'.Flow),
      ∑ ip, (Inst.pricedCost τ' (Inst.constExt g') l x ip -
        Inst.pricedCost τ' (Inst.constExt g') l y ip) * (x ip - y ip) =
      ∑ ip, (τ' x ip - τ' y ip) * (x ip - y ip) := by
    intro l x y
    refine Finset.sum_congr rfl fun ip _ => ?_
    simp only [Inst.pricedCost, Inst.constExt]; ring
  have hcost : ∀ l : J → ℝ, ContinuousOn (Inst.pricedCost τ' (Inst.constExt g') l) N'.feasible := by
    intro l
    refine continuousOn_pi.2 fun ip => ?_
    have h2 : ContinuousOn (fun y : N'.Flow => ∑ j, l j * Inst.constExt g' j y ip) N'.feasible := by
      simp only [Inst.constExt]
      exact continuousOn_const
    exact ((continuous_apply ip).comp_continuousOn hc).add h2
  have hmon' : ∀ x ∈ N'.feasible, ∀ y ∈ N'.feasible,
      0 ≤ ∑ ip, (τ' x ip - τ' y ip) * (x ip - y ip) := by
    intro x hx y hy
    rw [hpair]
    exact add_nonneg (hout x y) (hmon _ _ (hroad0 x hx) (hroad0 y hy))
  have hsm := fun l => section_1_2_smith_monotone N' (Inst.pricedCost τ' (Inst.constExt g') l)
    (hcost l) (fun x hx y hy => by rw [hshift]; exact hmon' x hx y hy)
  refine ⟨hmon', fun l => ⟨(hsm l).2.1, (hsm l).2.2.1, (hsm l).2.2.2.1⟩, fun hstr => ?_,
    fun l₁ l₂ j x₁ x₂ h₁ h₂ hk hj =>
      (lemma_4_1_monotone_costs N' τ' hmon' g' l₁ l₂ x₁ x₂ h₁ h₂).2.2 j hk hj⟩
  have hinj : ∀ x ∈ N'.feasible, ∀ y ∈ N'.feasible, road x = road y → x = y := by
    intro x hx y hy h
    funext ip
    rcases ip with ⟨i, _ | p⟩
    · have ex := hx.2 i
      have ey := hy.2 i
      change ∑ p : Option (N.P i), x ⟨i, p⟩ = N.d i at ex
      change ∑ p : Option (N.P i), y ⟨i, p⟩ = N.d i at ey
      rw [Fintype.sum_option] at ex ey
      have hs : ∑ p : N.P i, x ⟨i, some p⟩ = ∑ p : N.P i, y ⟨i, some p⟩ :=
        Finset.sum_congr rfl fun p _ => congrFun h ⟨i, p⟩
      linarith
    · exact congrFun h ⟨i, p⟩
  have hstr' : ∀ x ∈ N'.feasible, ∀ y ∈ N'.feasible, x ≠ y →
      0 < ∑ ip, (τ' x ip - τ' y ip) * (x ip - y ip) := by
    intro x hx y hy hne
    rw [hpair]
    exact add_pos_of_nonneg_of_pos (hout x y)
      (hstr _ _ (hroad0 x hx) (hroad0 y hy) fun h => hne (hinj x hx y hy h))
  intro l
  exact (hsm l).2.2.2.2 fun x hx y hy hne => by rw [hshift]; exact hstr' x hx y hy hne
