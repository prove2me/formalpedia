-- Prove2me | solution 1 for StrategicObfuscation.no_obfuscation_equilibria
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:18:34.635374+00:00
-- url     : https://prove2.me/submissions/e9f1a977-c052-4824-b414-d3d5775d8461

import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_db.hex_94.Def_StrategicObfuscation_IsDetection
import Definitions.hex_88.hex_f2.Def_StrategicObfuscation_IsEffort
import Definitions.hex_ec.hex_27.Def_StrategicObfuscation_IsEquilibrium

open Set

open StrategicObfuscation

private theorem zero_weight_effort (π : ℝ → ℝ → ℝ) (g α σ e : ℝ)
    (he : IsBestResponse π g α σ e) (hz : α * g = 0) : e = 0 := by
  have h := he.2 0 (le_refl 0)
  rw [hz] at h
  simp only [zero_mul, sub_zero, zero_sub] at h
  exact le_antisymm (by linarith) he.1

private theorem weight_effort_mono (p : ℝ → ℝ) (c d e f : ℝ)
    (hc : 0 ≤ c) (hcd : c < d) (he0 : 0 ≤ e) (hf0 : 0 ≤ f)
    (he : ∀ a, 0 ≤ a → c * (1 - p a) - a ≤ c * (1 - p e) - e)
    (hf : ∀ a, 0 ≤ a → d * (1 - p a) - a ≤ d * (1 - p f) - f) : e ≤ f := by
  by_contra h
  have hfe : f < e := lt_of_not_ge h
  have h1 := he f hf0
  have h2 := hf e he0
  have hp : p e < p f := by
    by_contra hle
    have hmul := mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (le_of_not_gt hle))
    nlinarith
  have hmul := mul_pos (sub_pos.mpr hcd) (sub_pos.mpr hp)
  nlinarith

private theorem probability_zero_lt_one {π : ℝ → ℝ → ℝ} (hπ : IsDetection π)
    {σ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) : π σ 0 < 1 := by
  have h := hπ.strictMono_zero σ ⟨hσ.1, hσ.2.le⟩ 1 (by simp) hσ.2
  rwa [hπ.one_zero] at h

private theorem belief_of_zero {π : ℝ → ℝ → ℝ} {V c p : ℝ} {E : ℝ → ℝ → ℝ}
    {σ α Q : ℝ} (hπ : IsDetection π) (hσ : σ ∈ Ico (0 : ℝ) 1)
    (h : IsEquilibrium π V c p E σ 0 α Q) : Q = p := by
  have hz := probability_zero_lt_one hπ hσ
  have hbayes := h.bayes
  have hm : (Q - p) * (1 - π σ 0) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (ne_of_gt (sub_pos.mpr hz)))

private theorem equilibrium_belief_le {π : ℝ → ℝ → ℝ} {V c g p : ℝ} {E : ℝ → ℝ → ℝ}
    {σ e α Q : ℝ} (hp1 : p ≤ 1) (hπ : IsDetection π) (hE : IsEffort π g E)
    (hσ : σ ∈ Ico (0 : ℝ) 1) (h : IsEquilibrium π V c p E σ e α Q) : Q ≤ p := by
  have he : 0 ≤ e := by rw [h.effort]; exact (hE α h.mem_alpha σ ⟨hσ.1, hσ.2.le⟩).1
  have hz := probability_zero_lt_one hπ hσ
  have hanti := hπ.anti_effort σ ⟨hσ.1, hσ.2.le⟩ 0 e (le_refl 0) he
  have hden : 1 - π σ 0 ≤ (1 - π σ 0) * p + (1 - π σ e) * (1 - p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hanti)]
  have hmul := mul_le_mul_of_nonneg_left hden h.mem_belief.1
  rw [h.bayes] at hmul
  nlinarith

private theorem alpha_of_negative {π : ℝ → ℝ → ℝ} {V c p : ℝ} {E : ℝ → ℝ → ℝ}
    {σ e α Q : ℝ} (h : IsEquilibrium π V c p E σ e α Q) (hneg : Q * V < c) : α = 0 := by
  have ho := h.optimal 0 (by simp)
  have ha : α ≤ 0 := by
    by_contra hn
    have hm := mul_neg_of_pos_of_neg (lt_of_not_ge hn) (sub_neg.mpr hneg)
    simpa using (not_lt_of_ge (by simpa using ho) hm)
  exact le_antisymm ha h.mem_alpha.1

private theorem selected_effort_zero {π : ℝ → ℝ → ℝ} {g : ℝ} {E : ℝ → ℝ → ℝ}
    (hg : 0 < g) (hE : IsEffort π g E) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hmax : E 1 σ = 0) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) : E α σ = 0 := by
  by_cases heq : α = 1
  · simpa [heq] using hmax
  have he := hE α hα σ hσ
  have hf := hE 1 (by simp) σ hσ
  have hl := weight_effort_mono (π σ) (α * g) (1 * g) _ _ (mul_nonneg hα.1 hg.le)
    (mul_lt_mul_of_pos_right (lt_of_le_of_ne hα.2 heq) hg) he.1 hf.1 he.2 hf.2
  rw [hmax] at hl
  exact le_antisymm hl he.1

private theorem make_zero_equilibrium {π : ℝ → ℝ → ℝ} {V c p : ℝ} {E : ℝ → ℝ → ℝ}
    {σ α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (he : E α σ = 0)
    (ha : α ∈ Icc (0 : ℝ) 1)
    (ho : ∀ a ∈ Icc (0 : ℝ) 1, a * (p * V - c) ≤ α * (p * V - c)) :
    IsEquilibrium π V c p E σ 0 α p := by
  refine ⟨he.symm, ha, ⟨hp0, hp1⟩, ?_, ho⟩
  ring

theorem solution {V c g p : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hcV : c < V) (hg : 0 < g) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hπ : IsDetection π) (hE : IsEffort π g E)
    {σ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) :
    (p * V < c → ∀ e α Q, IsEquilibrium π V c p E σ e α Q ↔ e = 0 ∧ α = 0 ∧ Q = p) ∧
    (p * V = c → ∀ e α Q, IsEquilibrium π V c p E σ e α Q → e = 0 ∧ Q = p) ∧
    (p * V = c → E 1 σ = 0 → ∀ α ∈ Icc (0 : ℝ) 1, IsEquilibrium π V c p E σ 0 α p) ∧
    (c < p * V → E 1 σ = 0 →
      ∀ e α Q, IsEquilibrium π V c p E σ e α Q ↔ e = 0 ∧ α = 1 ∧ Q = p)  := by
  have hV : 0 < V := hc.trans hcV
  have hσc : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.le⟩
  have hz : E 0 σ = 0 := zero_weight_effort π g 0 σ (E 0 σ)
    (hE 0 (by simp) σ hσc) (zero_mul _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hpVc e α Q
    constructor
    · intro h
      have hQ := equilibrium_belief_le hp1 hπ hE hσ h
      have hneg : Q * V < c := (mul_le_mul_of_nonneg_right hQ hV.le).trans_lt hpVc
      have ha := alpha_of_negative h hneg
      have he : e = 0 := by rw [h.effort, ha, hz]
      have hb : Q = p := belief_of_zero hπ hσ (he ▸ h)
      exact ⟨he, ha, hb⟩
    · rintro ⟨rfl, rfl, rfl⟩
      apply make_zero_equilibrium hp0 hp1 hz (by simp)
      intro a ha
      simpa using mul_nonpos_of_nonneg_of_nonpos ha.1 (sub_nonpos.mpr hpVc.le)
  · intro hpVc e α Q h
    have heBR : IsBestResponse π g α σ e := by
      rw [h.effort]
      exact hE α h.mem_alpha σ hσc
    have hpPos : 0 < p := by nlinarith
    have hpLt : p < 1 := by nlinarith
    have hQ := equilibrium_belief_le hp1 hπ hE hσ h
    have hQeq : Q = p := by
      by_contra hne
      have hQlt : Q < p := lt_of_le_of_ne hQ hne
      have hneg : Q * V < c := by nlinarith [mul_lt_mul_of_pos_right hQlt hV]
      have ha := alpha_of_negative h hneg
      have he : e = 0 := by rw [h.effort, ha, hz]
      exact hne (belief_of_zero hπ hσ (he ▸ h))
    have hbayes := h.bayes
    rw [hQeq] at hbayes
    have hm : (p * (1 - p)) * (π σ 0 - π σ e) = 0 := by nlinarith
    have hpieq : π σ 0 = π σ e := sub_eq_zero.mp
      ((mul_eq_zero.mp hm).resolve_left (ne_of_gt (mul_pos hpPos (sub_pos.mpr hpLt))))
    have hbest := heBR.2 0 (le_refl 0)
    rw [hpieq] at hbest
    have he : e = 0 := le_antisymm (by linarith) heBR.1
    exact ⟨he, hQeq⟩
  · intro hpVc hmax α hα
    apply make_zero_equilibrium hp0 hp1 (selected_effort_zero hg hE hσc hmax hα) hα
    intro a ha
    simp [hpVc]
  · intro hpVc hmax e α Q
    constructor
    · intro h
      have he : e = 0 := by
        rw [h.effort]
        exact selected_effort_zero hg hE hσc hmax h.mem_alpha
      have hQ : Q = p := belief_of_zero hπ hσ (he ▸ h)
      have ho := h.optimal 1 (by simp)
      rw [hQ] at ho
      have ha : α = 1 := by
        have hlt : 0 < p * V - c := sub_pos.mpr hpVc
        have hge : 1 ≤ α := by
          by_contra hn
          have hm := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hlt
          linarith
        exact le_antisymm h.mem_alpha.2 hge
      exact ⟨he, ha, hQ⟩
    · rintro ⟨rfl, rfl, rfl⟩
      apply make_zero_equilibrium hp0 hp1 hmax (by simp)
      intro a ha
      exact mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr hpVc.le)
