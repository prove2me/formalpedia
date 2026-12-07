-- Prove2me | solution 1 for DRORSEquiv.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:25:58.258067+00:00
-- url     : https://prove2.me/submissions/3231d7f0-f511-4153-a355-7df32ced466f

import Mathlib
import Definitions.hex_85.hex_08.Def_DRORSEquiv_rsValue

open scoped ENNReal

namespace DRORSEquiv

theorem ereal_coe_sum {ι : Type*} (t : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ t, g i : ℝ) : EReal) = ∑ i ∈ t, (g i : EReal) :=
  map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) g t

/-- A feasible point has real per-sample bounds `a s` on the inner suprema with mean at most `τ`. -/
theorem feasible_bounds {E Ω : Type*} {S : ℕ} (M : Model E Ω S) (τ : ℝ) (x : E) (k : ℝ)
    (h : worstCaseLoss M x k ≤ (τ : EReal)) :
    ∃ a : Fin S → ℝ, (∀ s, ∀ z ∈ M.Z, M.f x z - k * M.ρ z (M.zhat s) ≤ a s) ∧
      (1 / (S : ℝ)) * ∑ s, a s ≤ τ := by
  rcases Nat.eq_zero_or_pos S with hS | hS
  · subst hS
    refine ⟨fun _ => 0, fun s => s.elim0, ?_⟩
    simpa [worstCaseLoss] using h
  rcases M.Z.eq_empty_or_nonempty with hZ | ⟨z₀, hz₀⟩
  · refine ⟨fun _ => τ, by simp [hZ], ?_⟩
    have : (S : ℝ) ≠ 0 := by positivity
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    field_simp
    rfl
  set A : Fin S → EReal := fun s => ⨆ z ∈ M.Z, ((M.f x z - k * M.ρ z (M.zhat s) : ℝ) : EReal)
    with hA
  have hlow : ∀ s, ((M.f x z₀ - k * M.ρ z₀ (M.zhat s) : ℝ) : EReal) ≤ A s := fun s =>
    le_biSup (fun z => ((M.f x z - k * M.ρ z (M.zhat s) : ℝ) : EReal)) hz₀
  have hSpos : (0 : ℝ) < 1 / (S : ℝ) := by positivity
  have hsum : ∑ s, A s ≤ ((S * τ : ℝ) : EReal) := by
    have h' : ((1 / (S : ℝ) : ℝ) : EReal) * ∑ s, A s ≤ (τ : EReal) := h
    have := mul_le_mul_of_nonneg_left h' (show (0 : EReal) ≤ ((S : ℝ) : EReal) by
      exact_mod_cast (Nat.cast_nonneg S))
    rw [← mul_assoc, ← EReal.coe_mul, mul_one_div_cancel (by positivity), EReal.coe_one,
      one_mul] at this
    simpa [EReal.coe_mul] using this
  have hfin : ∀ s, A s ≠ ⊤ := by
    intro s hs
    have hle : ∑ t, (if t = s then A s else ((M.f x z₀ - k * M.ρ z₀ (M.zhat t) : ℝ) : EReal))
        ≤ ∑ t, A t := by
      refine Finset.sum_le_sum fun t _ => ?_
      split_ifs with h
      · subst h; rfl
      · exact hlow t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), if_pos rfl] at hle
    have hrest : ∑ t ∈ Finset.univ.erase s, (if t = s then A s else
        ((M.f x z₀ - k * M.ρ z₀ (M.zhat t) : ℝ) : EReal)) =
        ((∑ t ∈ Finset.univ.erase s, (M.f x z₀ - k * M.ρ z₀ (M.zhat t)) : ℝ) : EReal) := by
      rw [ereal_coe_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [if_neg (Finset.ne_of_mem_erase ht)]
    rw [hrest, hs, EReal.top_add_coe] at hle
    exact EReal.coe_ne_top _ (top_le_iff.1 (hle.trans hsum))
  have hbot : ∀ s, A s ≠ ⊥ := fun s => ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hlow s)
  refine ⟨fun s => (A s).toReal, fun s z hz => ?_, ?_⟩
  · have : ((M.f x z - k * M.ρ z (M.zhat s) : ℝ) : EReal) ≤ A s :=
      le_biSup (fun z => ((M.f x z - k * M.ρ z (M.zhat s) : ℝ) : EReal)) hz
    rw [← EReal.coe_toReal (hfin s) (hbot s)] at this
    exact_mod_cast this
  · have hcoe : ∑ s, A s = ((∑ s, (A s).toReal : ℝ) : EReal) := by
      rw [ereal_coe_sum]
      exact Finset.sum_congr rfl fun s _ => (EReal.coe_toReal (hfin s) (hbot s)).symm
    rw [hcoe] at hsum
    have hsum' : ∑ s, (A s).toReal ≤ S * τ := by exact_mod_cast hsum
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith

/-- Real per-sample bounds with mean at most `τ` give the worst-case-loss constraint. -/
theorem bounds_feasible {E Ω : Type*} {S : ℕ} (M : Model E Ω S) (τ : ℝ) (x : E) (k : ℝ)
    (a : Fin S → ℝ) (ha : ∀ s, ∀ z ∈ M.Z, M.f x z - k * M.ρ z (M.zhat s) ≤ a s)
    (hτ : (1 / (S : ℝ)) * ∑ s, a s ≤ τ) : worstCaseLoss M x k ≤ (τ : EReal) := by
  unfold worstCaseLoss
  have h1 : ∑ s : Fin S, ⨆ z ∈ M.Z, ((M.f x z - k * M.ρ z (M.zhat s) : ℝ) : EReal) ≤
      ((∑ s, a s : ℝ) : EReal) := by
    rw [ereal_coe_sum]
    exact Finset.sum_le_sum fun s _ => iSup₂_le fun z hz => by exact_mod_cast ha s z hz
  have h0 : (0 : EReal) ≤ ((1 / (S : ℝ) : ℝ) : EReal) := by
    exact_mod_cast (show (0 : ℝ) ≤ 1 / (S : ℝ) by positivity)
  calc ((1 / (S : ℝ) : ℝ) : EReal) *
        ∑ s : Fin S, ⨆ z ∈ M.Z, ((M.f x z - k * M.ρ z (M.zhat s) : ℝ) : EReal)
      ≤ ((1 / (S : ℝ) : ℝ) : EReal) * ((∑ s, a s : ℝ) : EReal) :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = (((1 / (S : ℝ)) * ∑ s, a s : ℝ) : EReal) := by rw [EReal.coe_mul]
    _ ≤ (τ : EReal) := by exact_mod_cast hτ

theorem feasible_combo {E Ω : Type*} [AddCommGroup E] [Module ℝ E] {S : ℕ} (M : Model E Ω S)
    (hX : Convex ℝ M.X) (hf : ∀ z ∈ M.Z, ConvexOn ℝ M.X (fun x => M.f x z))
    (τ₁ τ₂ l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (x₁ x₂ : E) (k₁ k₂ : ℝ)
    (h₁ : IsFeasible M τ₁ x₁ k₁) (h₂ : IsFeasible M τ₂ x₂ k₂) :
    IsFeasible M (l * τ₁ + (1 - l) * τ₂) (l • x₁ + (1 - l) • x₂) (l * k₁ + (1 - l) * k₂) := by
  obtain ⟨hx₁, hk₁, hw₁⟩ := h₁
  obtain ⟨hx₂, hk₂, hw₂⟩ := h₂
  obtain ⟨a, ha, haτ⟩ := feasible_bounds M τ₁ x₁ k₁ hw₁
  obtain ⟨b, hb, hbτ⟩ := feasible_bounds M τ₂ x₂ k₂ hw₂
  have hm : 0 ≤ 1 - l := by linarith
  refine ⟨hX hx₁ hx₂ hl0 hm (by ring), by positivity, ?_⟩
  refine bounds_feasible M _ _ _ (fun s => l * a s + (1 - l) * b s) (fun s z hz => ?_) ?_
  · have hc := (hf z hz).2 hx₁ hx₂ hl0 hm (by ring)
    simp only [smul_eq_mul] at hc
    have e1 := mul_le_mul_of_nonneg_left (ha s z hz) hl0
    have e2 := mul_le_mul_of_nonneg_left (hb s z hz) hm
    nlinarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have e1 := mul_le_mul_of_nonneg_left haτ hl0
    have e2 := mul_le_mul_of_nonneg_left hbτ hm
    nlinarith

end DRORSEquiv

open DRORSEquiv in
theorem solution {E Ω : Type*} [AddCommGroup E] [Module ℝ E] {S : ℕ} (M : Model E Ω S)
    (hX : Convex ℝ M.X) (hf : ∀ z ∈ M.Z, ConvexOn ℝ M.X (fun x => M.f x z))
    (τ₁ τ₂ l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    rsValue M (l * τ₁ + (1 - l) * τ₂) ≤
      ENNReal.ofReal l * rsValue M τ₁ + ENNReal.ofReal (1 - l) * rsValue M τ₂ := by
  rcases hl0.eq_or_lt with rfl | hl0'
  · simp
  rcases hl1.eq_or_lt with rfl | hl1'
  · simp
  have hm : 0 < 1 - l := by linarith
  unfold rsValue
  rw [ENNReal.mul_iInf_of_ne (by simpa using hl0') ENNReal.ofReal_ne_top,
    ENNReal.mul_iInf_of_ne (by simpa using hm) ENNReal.ofReal_ne_top]
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hl0').ne' ENNReal.ofReal_ne_top,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hm).ne' ENNReal.ofReal_ne_top,
    ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun x₂ => le_iInf fun k₂ => le_iInf fun h₂ => le_iInf fun x₁ =>
    le_iInf fun k₁ => le_iInf fun h₁ => ?_
  refine (iInf_le _ (l • x₁ + (1 - l) • x₂)).trans <| (iInf_le _ (l * k₁ + (1 - l) * k₂)).trans <|
    (iInf_le _ (feasible_combo M hX hf τ₁ τ₂ l hl0 hl1 x₁ x₂ k₁ k₂ h₁ h₂)).trans ?_
  rw [ENNReal.ofReal_add (by have := h₁.2.1; positivity) (by have := h₂.2.1; positivity),
    ENNReal.ofReal_mul hl0, ENNReal.ofReal_mul hm.le]
