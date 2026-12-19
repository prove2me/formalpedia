-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_speed_dependent_free_flow_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:14:58.328927+00:00
-- url     : https://prove2.me/submissions/b8f400c4-f85d-4e71-b4bd-6a34cacde4b0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => 1 + x ip
    let ℓ : N.Path → ℝ := fun _ => 1
    let e : ℝ → ℝ := fun v => v
    let g : Unit → N.Flow → N.Flow := fun _ x ip => ℓ ip * e (ℓ ip / τ x ip)
    (∀ x : N.Flow, x ∈ N.WE τ g (fun _ => 0) ↔ x ⟨(), 0⟩ = 1 / 2 ∧ x ⟨(), 1⟩ = 1 / 2) ∧
    (∀ x : N.Flow, x ∈ N.WE τ g (fun _ => 3) ↔
      (x ⟨(), 0⟩ = 1 / 2 ∧ x ⟨(), 1⟩ = 1 / 2) ∨ (x ⟨(), 0⟩ = 1 ∧ x ⟨(), 1⟩ = 0) ∨
        (x ⟨(), 0⟩ = 0 ∧ x ⟨(), 1⟩ = 1)) ∧
    ¬ Convex ℝ (N.WE τ g (fun _ => 3)) ∧
    (∀ x ∈ N.WE τ g (fun _ => 3), x ⟨(), 0⟩ = 1 / 2 → N.totalExt g () x = 2 / 3) ∧
    (∀ x ∈ N.WE τ g (fun _ => 3), x ⟨(), 0⟩ ≠ 1 / 2 → N.totalExt g () x = 1 / 2) := by
  intro N τ ℓ e g
  have hall : ∀ ip : N.Path, ip = ⟨(), 0⟩ ∨ ip = ⟨(), 1⟩ := by
    rintro ⟨u, p⟩
    have hu : u = () := rfl
    subst hu
    fin_cases p
    · left; rfl
    · right; rfl
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    exact Fin.sum_univ_two (fun p => f ⟨default, p⟩)
  have hfeas : ∀ x : N.Flow, x ∈ N.feasible ↔ 0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧
      x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 := by
    intro x
    constructor
    · rintro ⟨h0, hd⟩
      refine ⟨h0 _, h0 _, ?_⟩
      have := hd ()
      rw [Fin.sum_univ_two] at this
      exact this
    · rintro ⟨h0, h1, hs⟩
      refine ⟨fun ip => ?_, fun i => ?_⟩
      · rcases hall ip with rfl | rfl
        · exact h0
        · exact h1
      · show ∑ p : Fin 2, x ⟨i, p⟩ = 1
        rw [Fin.sum_univ_two]; exact hs
  have hc : ∀ (t : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ g (fun _ => t) x ip = 1 + x ip + t / (1 + x ip) := by
    intro t x ip
    simp only [Inst.pricedCost, Finset.univ_unique, Finset.sum_singleton]
    show (1 + x ip) + t * (1 * (1 / (1 + x ip))) = _
    ring
  have hW : ∀ (t : ℝ) (x : N.Flow), x ∈ N.WE τ g (fun _ => t) ↔
      (0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧ x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1) ∧
      (0 < x ⟨(), 0⟩ → 1 + x ⟨(), 0⟩ + t / (1 + x ⟨(), 0⟩) ≤
        1 + x ⟨(), 1⟩ + t / (1 + x ⟨(), 1⟩)) ∧
      (0 < x ⟨(), 1⟩ → 1 + x ⟨(), 1⟩ + t / (1 + x ⟨(), 1⟩) ≤
        1 + x ⟨(), 0⟩ + t / (1 + x ⟨(), 0⟩)) := by
    intro t x
    constructor
    · rintro ⟨hf, hw⟩
      refine ⟨(hfeas x).1 hf, fun h => ?_, fun h => ?_⟩
      · have := hw () 0 1 h; rwa [hc, hc] at this
      · have := hw () 1 0 h; rwa [hc, hc] at this
    · rintro ⟨hf, h01, h10⟩
      refine ⟨(hfeas x).2 hf, fun i p q hp => ?_⟩
      change Inst.pricedCost τ g _ x ⟨i, p⟩ ≤ Inst.pricedCost τ g _ x ⟨i, q⟩
      rcases hall ⟨i, p⟩ with h | h <;> rcases hall ⟨i, q⟩ with h' | h' <;>
        rw [h, h'] <;> rw [h] at hp <;> simp only [hc] <;>
        first | exact le_rfl | exact h01 hp | exact h10 hp
  -- the sign identity for the comparison of the two priced costs
  have hid : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      (1 + (1 - s) + 3 / (1 + (1 - s))) - (1 + s + 3 / (1 + s)) =
        (2 * s - 1) * ((3 - (1 + s) * (2 - s)) / ((1 + s) * (2 - s))) := by
    intro s h0 h1
    have ha : (1 + s) ≠ 0 := by linarith
    have hb : (1 + (1 - s)) ≠ 0 := by linarith
    have hb' : (2 - s) ≠ 0 := by linarith
    field_simp
    ring
  have hq : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < (3 - (1 + s) * (2 - s)) / ((1 + s) * (2 - s)) := by
    intro s h0 h1
    apply div_pos
    · nlinarith
    · apply mul_pos <;> linarith
  have h0char : ∀ x : N.Flow, x ∈ N.WE τ g (fun _ => 0) ↔
    x ⟨(), 0⟩ = 1 / 2 ∧ x ⟨(), 1⟩ = 1 / 2 := by
    intro x
    rw [hW]
    simp only [zero_div, add_zero]
    constructor
    · rintro ⟨⟨h0, h1, hs⟩, h01, h10⟩
      have hp0 : 0 < x ⟨(), 0⟩ := by
        rcases h0.lt_or_eq with h | h
        · exact h
        · have := h10 (by linarith); linarith
      have hp1 : 0 < x ⟨(), 1⟩ := by
        rcases h1.lt_or_eq with h | h
        · exact h
        · have := h01 hp0; linarith
      have := h01 hp0
      have := h10 hp1
      constructor <;> linarith
    · rintro ⟨e0, e1⟩
      refine ⟨⟨by rw [e0]; norm_num, by rw [e1]; norm_num, by rw [e0, e1]; norm_num⟩,
        fun _ => by rw [e0, e1], fun _ => by rw [e0, e1]⟩
  have h3 : ∀ x : N.Flow, x ∈ N.WE τ g (fun _ => 3) ↔
    (x ⟨(), 0⟩ = 1 / 2 ∧ x ⟨(), 1⟩ = 1 / 2) ∨ (x ⟨(), 0⟩ = 1 ∧ x ⟨(), 1⟩ = 0) ∨
      (x ⟨(), 0⟩ = 0 ∧ x ⟨(), 1⟩ = 1) := by
    intro x
    rw [hW]
    constructor
    · rintro ⟨⟨h0, h1, hs⟩, h01, h10⟩
      have hx1 : x ⟨(), 1⟩ = 1 - x ⟨(), 0⟩ := by linarith
      rw [hx1] at h01 h10 ⊢
      set s := x ⟨(), 0⟩ with hsdef
      have hs1 : s ≤ 1 := by linarith
      have hI := hid s h0 hs1
      have hQ := hq s h0 hs1
      rcases h0.lt_or_eq with hpos | hzero
      · rcases (show 0 ≤ 1 - s by linarith).lt_or_eq with hpos1 | hone
        · -- interior: both inequalities, so the difference vanishes
          have d1 := h01 hpos
          have d2 := h10 hpos1
          have hz : (2 * s - 1) * ((3 - (1 + s) * (2 - s)) / ((1 + s) * (2 - s))) = 0 := by
            linarith
          rcases mul_eq_zero.1 hz with h | h
          · left; constructor <;> linarith
          · exact absurd h hQ.ne'
        · right; left; constructor <;> linarith
      · right; right; constructor <;> linarith
    · intro h
      have key : ∀ s : ℝ, (s = 1 / 2 ∨ s = 1 ∨ s = 0) → x ⟨(), 0⟩ = s →
          x ⟨(), 1⟩ = 1 - s → ((0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧ x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1) ∧
          (0 < x ⟨(), 0⟩ → 1 + x ⟨(), 0⟩ + 3 / (1 + x ⟨(), 0⟩) ≤
            1 + x ⟨(), 1⟩ + 3 / (1 + x ⟨(), 1⟩)) ∧
          (0 < x ⟨(), 1⟩ → 1 + x ⟨(), 1⟩ + 3 / (1 + x ⟨(), 1⟩) ≤
            1 + x ⟨(), 0⟩ + 3 / (1 + x ⟨(), 0⟩))) := by
        intro s hs e0 e1
        rw [e0, e1]
        rcases hs with rfl | rfl | rfl <;> norm_num
      rcases h with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩
      · exact key (1 / 2) (Or.inl rfl) e0 (by rw [e1]; norm_num)
      · exact key 1 (Or.inr (Or.inl rfl)) e0 (by rw [e1]; norm_num)
      · exact key 0 (Or.inr (Or.inr rfl)) e0 (by rw [e1]; norm_num)
  have hE : ∀ x : N.Flow, N.totalExt g () x =
      1 / (1 + x ⟨(), 0⟩) * x ⟨(), 0⟩ + 1 / (1 + x ⟨(), 1⟩) * x ⟨(), 1⟩ := by
    intro x
    show ∑ ip, (1 * (1 / (1 + x ip))) * x ip = _
    rw [hsum]; ring
  refine ⟨h0char, h3, ?_, ?_, ?_⟩
  · intro hconv
    let x₁ : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let x₂ : N.Flow := fun _ => 1 / 2
    have a0 : x₁ ⟨(), 0⟩ = 1 := by show (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) = 1; simp
    have a1 : x₁ ⟨(), 1⟩ = 0 := by show (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 0; simp
    have hx₁ : x₁ ∈ N.WE τ g (fun _ => 3) := (h3 x₁).2 (Or.inr (Or.inl ⟨a0, a1⟩))
    have hx₂ : x₂ ∈ N.WE τ g (fun _ => 3) := (h3 x₂).2 (Or.inl ⟨rfl, rfl⟩)
    have hm := hconv hx₁ hx₂ (show (0:ℝ) ≤ 1 / 2 by norm_num) (show (0:ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    have hm0 : ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ⟨(), 0⟩ = 3 / 4 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a0, x₂]; norm_num
    have hm1 : ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ⟨(), 1⟩ = 1 / 4 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a1, x₂]; norm_num
    rcases (h3 _).1 hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hm0] at h <;> norm_num at h
  · intro x hx h
    rcases (h3 x).1 hx with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [hE, e0, e1] <;> norm_num
    all_goals (rw [e0] at h; norm_num at h)
  · intro x hx h
    rcases (h3 x).1 hx with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact absurd e0 h
    · rw [hE, e0, e1]; norm_num
    · rw [hE, e0, e1]; norm_num
