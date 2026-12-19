-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_bpr_emission_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:55:20.112961+00:00
-- url     : https://prove2.me/submissions/11215550-731a-49fd-9f99-ba5a7ebce42b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_b4.hex_c3.Thm_CarbonPricingTraffic_section_6_bpr_gap_load_distance

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α β γ θ g : E → ℝ) (κ : ℝ)
    (hκ : 0 ≤ κ) (hκe : ∀ e, κ ≤ α e * β e / γ e ^ 4) (hg : ∀ e, 0 ≤ g e)
    (x xs : N.Flow) (hx : x ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    let c : N.Flow → N.Flow := fun z ip => ∑ e ∈ Finset.univ.filter (uses ip),
      (α e * (1 + β e * (load z e / γ e) ^ 4) + θ e)
    N.IsWardrop c xs →
    let gap : ℝ := ∑ ip, c x ip * x ip -
      ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c x ⟨i, p⟩)
    κ * |∑ e, g e * load x e - ∑ e, g e * load xs e| ^ 5 ≤ (∑ e, g e) ^ 5 * gap := by
  intro load c hxs gap
  obtain ⟨hsum, hedge⟩ :=
    section_6_bpr_gap_load_distance N uses α β γ θ κ hκ hκe x xs hx hxs
  have hgap : 0 ≤ gap := le_trans (mul_nonneg hκ (Finset.sum_nonneg fun e _ =>
    pow_nonneg (abs_nonneg _) 5)) hsum
  have hS : 0 ≤ ∑ e, g e := Finset.sum_nonneg fun e _ => hg e
  rcases isEmpty_or_nonempty E with hE | hE
  · simp [Finset.univ_eq_empty]
  obtain ⟨e0, -, he0⟩ := Finset.exists_max_image Finset.univ
    (fun e => |load x e - load xs e|) Finset.univ_nonempty
  set M := |load x e0 - load xs e0| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  have hdiff : |∑ e, g e * load x e - ∑ e, g e * load xs e| ≤ (∑ e, g e) * M := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ e, (g e * load x e - g e * load xs e)|
        ≤ ∑ e, |g e * load x e - g e * load xs e| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ e, g e * |load x e - load xs e| := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hg e)]
      _ ≤ ∑ e, g e * M :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (he0 e (Finset.mem_univ e)) (hg e)
      _ = (∑ e, g e) * M := by rw [Finset.sum_mul]
  have h5 : |∑ e, g e * load x e - ∑ e, g e * load xs e| ^ 5 ≤ ((∑ e, g e) * M) ^ 5 :=
    pow_le_pow_left₀ (abs_nonneg _) hdiff 5
  calc κ * |∑ e, g e * load x e - ∑ e, g e * load xs e| ^ 5
      ≤ κ * ((∑ e, g e) * M) ^ 5 := mul_le_mul_of_nonneg_left h5 hκ
    _ = (∑ e, g e) ^ 5 * (κ * M ^ 5) := by ring
    _ ≤ (∑ e, g e) ^ 5 * gap := mul_le_mul_of_nonneg_left (hedge e0) (pow_nonneg hS 5)
