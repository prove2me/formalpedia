-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_bpr_travel_time_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:57:59.429245+00:00
-- url     : https://prove2.me/submissions/613d95be-9d96-4ec1-ae92-33d77ce8d51d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_b4.hex_c3.Thm_CarbonPricingTraffic_section_6_bpr_gap_load_distance

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α β γ θ : E → ℝ) (κ : ℝ)
    (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e) (hγ : ∀ e, 0 < γ e)
    (hκ : 0 ≤ κ) (hκe : ∀ e, κ ≤ α e * β e / γ e ^ 4)
    (x xs : N.Flow) (hx : x ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    let c : N.Flow → N.Flow := fun z ip => ∑ e ∈ Finset.univ.filter (uses ip),
      (α e * (1 + β e * (load z e / γ e) ^ 4) + θ e)
    N.IsWardrop c xs →
    let gap : ℝ := ∑ ip, c x ip * x ip -
      ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c x ⟨i, p⟩)
    let T : N.Flow → ℝ := fun z => ∑ e, α e * (1 + β e * (load z e / γ e) ^ 4) * load z e
    let L : E → ℝ := fun e => α e * (1 + 5 * β e * ((∑ i, N.d i) / γ e) ^ 4)
    κ * |T x - T xs| ^ 5 ≤ (∑ e, L e) ^ 5 * gap := by
  intro load c hxs gap T L
  obtain ⟨hsum, hedge⟩ :=
    section_6_bpr_gap_load_distance N uses α β γ θ κ hκ hκe x xs hx hxs
  set D := ∑ i, N.d i with hD
  -- loads of feasible flows lie in [0, D]
  have lnn : ∀ z : N.Flow, z ∈ N.feasible → ∀ e, 0 ≤ load z e := fun z hz e =>
    Finset.sum_nonneg fun ip _ => hz.1 ip
  have lle : ∀ z : N.Flow, z ∈ N.feasible → ∀ e, load z e ≤ D := by
    intro z hz e
    have htot : ∑ ip : N.Path, z ip = D := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ => hz.2 i
    rw [← htot]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ip _ _ => hz.1 ip)
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => (N.d_pos i).le
  -- Lipschitz bound for one edge
  have lip : ∀ e (a b : ℝ), 0 ≤ a → a ≤ D → 0 ≤ b → b ≤ D →
      |α e * (1 + β e * (a / γ e) ^ 4) * a - α e * (1 + β e * (b / γ e) ^ 4) * b| ≤
        L e * |a - b| := by
    intro e a b ha haD hb hbD
    have hg := hγ e
    have hg4 : 0 < γ e ^ 4 := by positivity
    have e1 : α e * (1 + β e * (a / γ e) ^ 4) * a - α e * (1 + β e * (b / γ e) ^ 4) * b =
        α e * (a - b) + α e * β e / γ e ^ 4 *
          ((a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4)) := by
      field_simp
      ring
    have hs0 : 0 ≤ a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 := by positivity
    have hs : a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 ≤ 5 * D ^ 4 := by
      have h1 : a ^ 4 ≤ D ^ 4 := pow_le_pow_left₀ ha haD 4
      have h2 : a ^ 3 * b ≤ D ^ 3 * D :=
        mul_le_mul (pow_le_pow_left₀ ha haD 3) hbD hb (by positivity)
      have h3 : a ^ 2 * b ^ 2 ≤ D ^ 2 * D ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ ha haD 2) (pow_le_pow_left₀ hb hbD 2) (by positivity)
          (by positivity)
      have h4 : a * b ^ 3 ≤ D * D ^ 3 :=
        mul_le_mul haD (pow_le_pow_left₀ hb hbD 3) (by positivity) (by positivity)
      have h5 : b ^ 4 ≤ D ^ 4 := pow_le_pow_left₀ hb hbD 4
      nlinarith
    have hc : 0 ≤ α e * β e / γ e ^ 4 := div_nonneg (mul_nonneg (hα e) (hβ e)) hg4.le
    rw [e1]
    calc |α e * (a - b) + α e * β e / γ e ^ 4 *
          ((a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4))|
        ≤ |α e * (a - b)| + |α e * β e / γ e ^ 4 *
          ((a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4))| := abs_add_le _ _
      _ = α e * |a - b| + α e * β e / γ e ^ 4 *
          (|a - b| * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hα e), abs_of_nonneg hc,
            abs_of_nonneg hs0]
      _ ≤ α e * |a - b| + α e * β e / γ e ^ 4 * (|a - b| * (5 * D ^ 4)) := by
          gcongr
      _ = L e * |a - b| := by
          simp only [L]
          field_simp
          ring
  rcases isEmpty_or_nonempty E with hE | hE
  · simp [T, Finset.univ_eq_empty]
  obtain ⟨e0, -, he0⟩ := Finset.exists_max_image Finset.univ
    (fun e => |load x e - load xs e|) Finset.univ_nonempty
  set M := |load x e0 - load xs e0| with hM
  have hL : ∀ e, 0 ≤ L e := fun e => by
    have h1 := hβ e
    have h2 := hα e
    simp only [L]; positivity
  have hdiff : |T x - T xs| ≤ (∑ e, L e) * M := by
    simp only [T]
    rw [← Finset.sum_sub_distrib]
    calc |∑ e, (α e * (1 + β e * (load x e / γ e) ^ 4) * load x e -
            α e * (1 + β e * (load xs e / γ e) ^ 4) * load xs e)|
        ≤ ∑ e, |α e * (1 + β e * (load x e / γ e) ^ 4) * load x e -
            α e * (1 + β e * (load xs e / γ e) ^ 4) * load xs e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e, L e * |load x e - load xs e| := Finset.sum_le_sum fun e _ =>
          lip e _ _ (lnn x hx e) (lle x hx e) (lnn xs hxs.1 e) (lle xs hxs.1 e)
      _ ≤ ∑ e, L e * M := Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_left (he0 e (Finset.mem_univ e)) (hL e)
      _ = (∑ e, L e) * M := by rw [Finset.sum_mul]
  have hS : 0 ≤ ∑ e, L e := Finset.sum_nonneg fun e _ => hL e
  have h5 : |T x - T xs| ^ 5 ≤ ((∑ e, L e) * M) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hdiff 5
  calc κ * |T x - T xs| ^ 5 ≤ κ * ((∑ e, L e) * M) ^ 5 := mul_le_mul_of_nonneg_left h5 hκ
    _ = (∑ e, L e) ^ 5 * (κ * M ^ 5) := by ring
    _ ≤ (∑ e, L e) ^ 5 * gap := mul_le_mul_of_nonneg_left (hedge e0) (pow_nonneg hS 5)
