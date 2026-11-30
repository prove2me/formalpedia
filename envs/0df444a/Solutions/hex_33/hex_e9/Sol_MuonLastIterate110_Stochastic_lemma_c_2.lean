-- Prove2me | solution 1 for MuonLastIterate110.Stochastic.lemma_c_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:18:03.223465+00:00
-- url     : https://prove2.me/submissions/115d3d8e-3b47-4c31-b3c8-a8f300b8dbf3

import Mathlib
import Definitions.hex_af.hex_fd.Def_MuonLastIterate110_Stochastic_Muon
import Theorems.hex_7c.hex_ce.Thm_MuonLastIterate110_Stochastic_lemma_3_2

open scoped RealInnerProductSpace

namespace MuonLastIterate110.Stochastic.C2Aux

theorem hasGradient_of_A31 {m n : ℕ} {F : Mat m n → ℝ} {L Finf : ℝ}
    (hF : Assumption31 F L Finf) (x : Mat m n) : HasGradientAt F (gradient F x) x :=
  ((hF.1.differentiable (by norm_num)) x).hasGradientAt

theorem descent {m n : ℕ} {F : Mat m n → ℝ} {L Finf : ℝ}
    (hF : Assumption31 F L Finf) (X Y : Mat m n) :
    F Y ≤ F X + ⟪gradient F X, Y - X⟫ + L / 2 * ‖Y - X‖ ^ 2 := by
  set d := Y - X with hd
  have hL := hF.2.1
  let f : ℝ → ℝ := fun t => F (X + t • d) - t * ⟪gradient F X, d⟫ - L / 2 * t ^ 2 * ‖d‖ ^ 2
  let f' : ℝ → ℝ := fun t => ⟪gradient F (X + t • d), d⟫ - ⟪gradient F X, d⟫ - L * t * ‖d‖ ^ 2
  have hder : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => X + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add X
    have h2 : HasDerivAt (fun s : ℝ => F (X + s • d)) ⟪gradient F (X + t • d), d⟫ t := by
      have := (hasGradient_of_A31 hF (X + t • d)).hasFDerivAt.comp_hasDerivAt t h1
      exact this
    have h3 : HasDerivAt (fun s : ℝ => s * ⟪gradient F X, d⟫) ⟪gradient F X, d⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient F X, d⟫
    have h4 : HasDerivAt (fun s : ℝ => L / 2 * s ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2)
      rw [show ((2:ℕ):ℝ) * t ^ (2 - 1) = 2 * t by norm_num] at this
      exact this.congr_deriv (by ring)
    exact (h2.sub h3).sub h4
  have hanti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    · exact HasDerivAt.continuousOn (fun t _ => hder t)
    · intro t _; exact (hder t).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : (0:ℝ) < t := ht
      show ⟪gradient F (X + t • d), d⟫ - ⟪gradient F X, d⟫ - L * t * ‖d‖ ^ 2 ≤ 0
      rw [← inner_sub_left]
      have hcs := real_inner_le_norm (gradient F (X + t • d) - gradient F X) d
      have hlip := hF.2.2.2 (X + t • d) X
      have : X + t • d - X = t • d := by abel
      rw [this, norm_smul, Real.norm_of_nonneg ht'.le] at hlip
      have := mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
      nlinarith
  have := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
  simp only [f, one_smul, one_mul, zero_mul, sub_zero, one_pow] at this
  have hY : X + d = Y := by rw [hd]; abel
  rw [hY] at this
  have h0 : F (X + (0:ℝ) • d) = F X := by rw [zero_smul, add_zero]
  linarith


theorem psi_sub_le (ε : ℝ) (hε : 0 ≤ ε) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    psi ε a - psi ε b ≤ |a - b| := by
  unfold psi
  rcases hε.eq_or_lt with h0 | hpos
  · subst h0
    have e : ∀ x : ℝ, x ^ 2 / (x + 0) = x := by
      intro x; rw [add_zero]
      rcases eq_or_ne x 0 with hx | hx
      · subst hx; simp
      · field_simp
    rw [e, e]; exact le_abs_self _
  · have hA : 0 < a + ε := by linarith
    have hB : 0 < b + ε := by linarith
    set k := (a * b + ε * a + ε * b) / ((a + ε) * (b + ε)) with hk
    have hk0 : 0 ≤ k := div_nonneg (by positivity) (by positivity)
    have hk1 : k ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have heq : a ^ 2 / (a + ε) - b ^ 2 / (b + ε) = (a - b) * k := by
      rw [hk]; field_simp; ring
    rw [heq]
    calc (a - b) * k ≤ |a - b| * k := mul_le_mul_of_nonneg_right (le_abs_self _) hk0
      _ ≤ |a - b| * 1 := mul_le_mul_of_nonneg_left hk1 (abs_nonneg _)
      _ = |a - b| := mul_one _

end MuonLastIterate110.Stochastic.C2Aux

open MuonLastIterate110.Stochastic in
theorem solution {m n : ℕ} (F : Mat m n → ℝ) (L Finf : ℝ) (hF : Assumption31 F L Finf)
    (J : ℕ) (hJ : 1 ≤ J) (ε : ℝ) (hε : 0 ≤ ε) (η : ℝ) (hη : 0 < η) (W N : Mat m n) :
    ellJ J * psi ε ‖gradient F W‖ - (ellJ J + uJ J) * ‖N - gradient F W‖
        ≤ ⟪gradient F W, Phi J ε N⟫ ∧
    F (W - η • Phi J ε N) ≤ F W - ellJ J * η * psi ε ‖gradient F W‖
        + (ellJ J + uJ J) * η * ‖N - gradient F W‖ + L * uJ J ^ 2 / 2 * η ^ 2 ∧
    |‖gradient F (W - η • Phi J ε N)‖ - ‖gradient F W‖| ≤ L * uJ J * η := by
  obtain ⟨⟨-, -, hl0, hlu⟩, h32⟩ := lemma_3_2 J hJ
  obtain ⟨-, hPu, hu1, hinner, -⟩ := h32 m n ε hε N
  set g := gradient F W with hg
  set D := Phi J ε N with hD
  set r := N - g with hr
  have hL := hF.2.1
  have hDu : ‖D‖ ≤ uJ J := hPu.trans hu1
  have hu0 : 0 ≤ uJ J := (norm_nonneg _).trans hDu
  -- (C.6)
  have hpsiN : ellJ J * psi ε ‖N‖ ≤ ⟪N, D⟫ := by
    unfold psi; exact hinner
  have hlip : psi ε ‖g‖ - psi ε ‖N‖ ≤ ‖r‖ := by
    have := C2Aux.psi_sub_le ε hε ‖g‖ ‖N‖ (norm_nonneg _) (norm_nonneg _)
    refine this.trans ?_
    rw [hr, abs_sub_comm]; exact abs_norm_sub_norm_le N g
  have hrD : ⟪r, D⟫ ≤ uJ J * ‖r‖ := by
    calc ⟪r, D⟫ ≤ ‖r‖ * ‖D‖ := real_inner_le_norm r D
      _ ≤ ‖r‖ * uJ J := mul_le_mul_of_nonneg_left hDu (norm_nonneg _)
      _ = uJ J * ‖r‖ := mul_comm _ _
  have hgD : ⟪g, D⟫ = ⟪N, D⟫ - ⟪r, D⟫ := by
    rw [hr, inner_sub_left]; ring
  have hC6 : ellJ J * psi ε ‖g‖ - (ellJ J + uJ J) * ‖r‖ ≤ ⟪g, D⟫ := by
    rw [hgD]
    have := mul_le_mul_of_nonneg_left hlip hl0.le
    nlinarith
  refine ⟨hC6, ?_, ?_⟩
  · have h := C2Aux.descent hF W (W - η • D)
    have e1 : W - η • D - W = -(η • D) := by abel
    rw [e1, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hη.le] at h
    have hD2 : ‖D‖ ^ 2 ≤ uJ J ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hDu 2
    have h6 := mul_le_mul_of_nonneg_left hC6 hη.le
    have : L / 2 * (η * ‖D‖) ^ 2 ≤ L * uJ J ^ 2 / 2 * η ^ 2 := by
      have := mul_le_mul_of_nonneg_left hD2 (by positivity : (0:ℝ) ≤ L / 2 * η ^ 2)
      nlinarith
    nlinarith
  · calc |‖gradient F (W - η • D)‖ - ‖g‖| ≤ ‖gradient F (W - η • D) - g‖ :=
          abs_norm_sub_norm_le _ _
      _ ≤ L * ‖W - η • D - W‖ := hF.2.2.2 _ _
      _ = L * (η * ‖D‖) := by
          rw [show W - η • D - W = -(η • D) by abel, norm_neg, norm_smul, Real.norm_of_nonneg hη.le]
      _ ≤ L * uJ J * η := by
          have := mul_le_mul_of_nonneg_left hDu (mul_nonneg hL.le hη.le)
          nlinarith
