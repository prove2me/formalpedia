-- Prove2me | solution 1 for PottsCIZeroFree.theorem_1_3
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T08:51:11.4802+00:00
-- url     : https://prove2.me/submissions/9bf227d6-4d54-44d9-8b71-200137df7a01

import Theorems.hex_be.hex_45.Thm_PottsCIZeroFree_lemma_3_2
import Theorems.hex_0a.hex_09.Thm_PottsCIZeroFree_proposition_3_4

open Classical

namespace PottsCIZeroFree

/-- Every monochromatic edge of `G[Λ]` under `τ` is monochromatic under `τ ∪ φ`. -/
theorem sol13_pinnedMono_le_monoCount {V : Type*} [Fintype V] (G : SimpleGraph V) (Λ : Set V)
    {q : ℕ} (τ : V → Fin q) (φ : {v // v ∉ Λ} → Fin q) :
    pinnedMono G Λ τ ≤ monoCount G (extend Λ τ φ) := by
  unfold pinnedMono monoCount
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro e ⟨he, hΛ, hd⟩
  refine ⟨he, ?_⟩
  induction e using Sym2.ind with
  | h a b =>
    have ha : a ∈ Λ := hΛ a (Sym2.mem_mk_left a b)
    have hb : b ∈ Λ := hΛ b (Sym2.mem_mk_right a b)
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
    simp [extend, ha, hb, hd]

/-- Display (3): `Z^τ_G = z^{m_G(τ)} Ẑ^τ_G` as polynomials. -/
theorem sol13_pinnedPoly_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (Λ : Set V) {q : ℕ}
    (τ : V → Fin q) :
    pinnedPoly G Λ τ = Polynomial.X ^ pinnedMono G Λ τ * normPinnedPoly G Λ τ := by
  unfold pinnedPoly normPinnedPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← pow_add, pinExp, Nat.add_sub_cancel' (sol13_pinnedMono_le_monoCount G Λ τ φ)]

theorem sol13_zero_mem_nbhd {ε : ℝ} (hε : 0 < ε) : (0 : ℂ) ∈ nbhd ε (Set.Icc 0 1) := by
  apply Metric.self_subset_thickening hε
  exact ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution (q Δ : ℕ) (hΔ : 2 ≤ Δ) (hq : Δ + 1 ≤ q) (𝒢 : GraphClass)
    (hdeg : DegBounded 𝒢 Δ) (hind : ClosedInduced 𝒢) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hi : CouplingIndependent q 𝒢 C₀ {0})
    (hii : ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ : ℝ, 0 ≤ Cδ ∧
      CouplingIndependent q 𝒢 Cδ (Set.Icc δ 1)) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ n (G : SimpleGraph (Fin n)), 𝒢 n G →
        ∀ (Λ : Set (Fin n)) (τ : Fin n → Fin q),
            (∀ z ∈ nbhd ε (Set.Icc 0 1), (normPinnedPoly G Λ τ).eval z ≠ 0) ∧
            (pinnedMono G Λ τ = 0 →
              ∀ z ∈ nbhd ε (Set.Icc 0 1), (pinnedPoly G Λ τ).eval z ≠ 0) ∧
            (1 ≤ pinnedMono G Λ τ →
              (∀ z ∈ nbhd ε (Set.Icc 0 1), (pinnedPoly G Λ τ).eval z = 0 ↔ z = 0) ∧
              Polynomial.rootMultiplicity 0 (pinnedPoly G Λ τ) = pinnedMono G Λ τ) := by
  -- the disc around `z = 0` (Proposition 3.4)
  obtain ⟨ρ₀, hρ₀, hdisc⟩ := proposition_3_4 q Δ hΔ hq C₀ hC₀
  -- the discs around `[δ, 1]` (Lemma 3.2), with `δ = min 1 (ρ₀/2)`
  set δ : ℝ := min 1 (ρ₀ / 2) with hδdef
  have hδ : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (half_pos hρ₀), min_le_left _ _⟩
  obtain ⟨Cδ, hCδ, hciδ⟩ := hii δ hδ
  obtain ⟨α, ε₁, _hα, hε₁, hpos⟩ := lemma_3_2 q Δ (by omega) hΔ δ hδ Cδ hCδ
  refine ⟨min ε₁ (ρ₀ / 2), lt_min hε₁ (half_pos hρ₀), ?_⟩
  intro n G hG Λ τ
  have hZ : ∀ z ∈ nbhd (min ε₁ (ρ₀ / 2)) (Set.Icc 0 1), (normPinnedPoly G Λ τ).eval z ≠ 0 := by
    intro z hz
    rw [nbhd, Metric.mem_thickening_iff] at hz
    obtain ⟨w, ⟨x, hx, rfl⟩, hzx⟩ := hz
    by_cases hxδ : δ ≤ x
    · refine (hpos 𝒢 hdeg hind hciδ n G hG Λ τ x ⟨hxδ, hx.2⟩).1 z ?_
      rw [← dist_eq_norm]
      exact lt_of_lt_of_le hzx (min_le_left _ _)
    · refine hdisc 𝒢 hdeg hind hi n G hG Λ τ z ?_
      have h1 : ‖z - (x : ℂ)‖ < ρ₀ / 2 := by
        rw [← dist_eq_norm]; exact lt_of_lt_of_le hzx (min_le_right _ _)
      have h2 : ‖(x : ℂ)‖ < ρ₀ / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
        exact lt_of_lt_of_le (lt_of_not_ge hxδ) (min_le_right _ _)
      calc ‖z‖ = ‖(z - (x : ℂ)) + (x : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ)‖ := norm_add_le _ _
        _ < ρ₀ / 2 + ρ₀ / 2 := add_lt_add h1 h2
        _ = ρ₀ := add_halves ρ₀
  have hZ0 : (normPinnedPoly G Λ τ).eval 0 ≠ 0 :=
    hZ 0 (sol13_zero_mem_nbhd (lt_min hε₁ (half_pos hρ₀)))
  refine ⟨hZ, ?_, ?_⟩
  · intro hm z hz
    rw [sol13_pinnedPoly_eq, hm, pow_zero, one_mul]
    exact hZ z hz
  · intro hm
    refine ⟨fun z hz => ?_, ?_⟩
    · rw [sol13_pinnedPoly_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h | h
        · exact pow_eq_zero_iff (by omega) |>.mp h
        · exact absurd h (hZ z hz)
      · rintro rfl
        rw [zero_pow (by omega), zero_mul]
    · have hp : normPinnedPoly G Λ τ ≠ 0 := by
        intro h; rw [h, Polynomial.eval_zero] at hZ0; exact hZ0 rfl
      rw [sol13_pinnedPoly_eq, Polynomial.rootMultiplicity_mul
        (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hp)]
      have hX : (Polynomial.X : Polynomial ℂ) = Polynomial.X - Polynomial.C 0 := by simp
      rw [hX, Polynomial.rootMultiplicity_X_sub_C_pow,
        Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hZ0), add_zero]
