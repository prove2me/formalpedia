-- Prove2me | solution 1 for PrideGuilt.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:10:48.89928+00:00
-- url     : https://prove2.me/submissions/a3e65605-ef2d-4d84-9df7-3f6b5da33498

import Mathlib
import Definitions.hex_b5.hex_fd.Def_PrideGuilt_Standing
import Definitions.hex_2c.hex_ab.Def_PrideGuilt_InOmega4
import Definitions.hex_c0.hex_cc.Def_PrideGuilt_tauMStar

namespace PrideGuilt.Supplement

open PrideGuilt

/-- **Theorem 1 (impact of pride and guilt on the interior recycling rate `τ*_m` in `Ω₄`),
corrected: the second line of (ii) reads `γ_P ≥`.**
Huang–Nguyen–Tseng–Chen–Kirshner, *Pride or Guilt?*, M&SOM 26(6) (2024), doi:10.1287/msom.2023.0721, Theorem 1, p.17 (PDF 18).

Fix every parameter except `γ_P, γ_G`, assume the standing assumptions, `γ_P, γ_G > 0` and
`(γ_P, γ_G) ∈ Ω₄`, and write `d = c_r − Δc`. The closed form `τ*_m(γ_P, γ_G)` has partial
derivatives in `γ_P` and in `γ_G` at this point, and
(i) `∂τ*_m/∂γ_P ≥ 0` if `(1 − b₁/b₀)γ_G ≤ d`, `∂τ*_m/∂γ_P < 0` if `(1 − b₁/b₀)γ_G > d`; the
  conditions are equivalent to `τ*_m ≤ 1/2` and `τ*_m > 1/2`;
(ii) `∂τ*_m/∂γ_G < 0` if `(1 − b₁/b₀)γ_P < d`, `∂τ*_m/∂γ_G ≥ 0` if `(1 − b₁/b₀)γ_P ≥ d`; the
  conditions are equivalent to `τ*_m < b₁/(2b₀)` and `τ*_m ≥ b₁/(2b₀)`;
(iii) `∂τ*_m/∂γ_P ≥ ∂τ*_m/∂γ_G` if `(b₀ − b₁)(γ_P + γ_G) ≤ 2b₀d`, `∂τ*_m/∂γ_P < ∂τ*_m/∂γ_G` if
  `(b₀ − b₁)(γ_P + γ_G) > 2b₀d`; the conditions are equivalent to `τ*_m ≤ 1/4 + b₁/(4b₀)` and
  `τ*_m > 1/4 + b₁/(4b₀)`.

**Formalization Note.** (ii) prints `γ_P ≤ (c_r − Δc)/(1 − b₁/b₀)` on its second line; this is a
slip for `≥` (the line's own "i.e., `τ*_m ≥ b₁/(2b₀)`" and the first line force it; with `≤` the
line fails at `b₀ = 1, b₁ = 1/2, c_n = 1, c_u = 1/2, c_e = 3/2, I_P = I_G = 0, γ_P = 3/2, γ_G = 1/5`).
The printed thresholds `γ_G ≤ d/(1 − b₁/b₀)`, `γ_P < d/(1 − b₁/b₀)`, `γ_P + γ_G ≤ 2b₀d/(b₀ − b₁)`
are multiplied out by the positive denominators; this is the same condition when `b₁ < b₀` and
the correct one at `b₁ = b₀`, where the printed quotients divide by `0`. `τ*_m` is the closed
form `tauMStar` of Proposition 5, which is how the paper defines it. The partial derivatives are
`deriv` of the one-variable sections, and their existence is part of the conclusion. -/
theorem theorem_1_p2o_stage3 (P : Params) (hP : Standing P) (γP γG : ℝ) (hγP : 0 < γP) (hγG : 0 < γG)
    (hΩ : InOmega4 P γP γG) :
    DifferentiableAt ℝ (fun x => tauMStar P x γG) γP ∧
    DifferentiableAt ℝ (fun y => tauMStar P γP y) γG ∧
    -- (i)
    ((1 - P.b1 / P.b0) * γG ≤ cr P - dc P → 0 ≤ deriv (fun x => tauMStar P x γG) γP) ∧
    (cr P - dc P < (1 - P.b1 / P.b0) * γG → deriv (fun x => tauMStar P x γG) γP < 0) ∧
    ((1 - P.b1 / P.b0) * γG ≤ cr P - dc P ↔ tauMStar P γP γG ≤ 1 / 2) ∧
    (cr P - dc P < (1 - P.b1 / P.b0) * γG ↔ 1 / 2 < tauMStar P γP γG) ∧
    -- (ii)
    ((1 - P.b1 / P.b0) * γP < cr P - dc P → deriv (fun y => tauMStar P γP y) γG < 0) ∧
    (cr P - dc P ≤ (1 - P.b1 / P.b0) * γP → 0 ≤ deriv (fun y => tauMStar P γP y) γG) ∧
    ((1 - P.b1 / P.b0) * γP < cr P - dc P ↔ tauMStar P γP γG < P.b1 / (2 * P.b0)) ∧
    (cr P - dc P ≤ (1 - P.b1 / P.b0) * γP ↔ P.b1 / (2 * P.b0) ≤ tauMStar P γP γG) ∧
    -- (iii)
    ((P.b0 - P.b1) * (γP + γG) ≤ 2 * P.b0 * (cr P - dc P) →
        deriv (fun y => tauMStar P γP y) γG ≤ deriv (fun x => tauMStar P x γG) γP) ∧
    (2 * P.b0 * (cr P - dc P) < (P.b0 - P.b1) * (γP + γG) →
        deriv (fun x => tauMStar P x γG) γP < deriv (fun y => tauMStar P γP y) γG) ∧
    ((P.b0 - P.b1) * (γP + γG) ≤ 2 * P.b0 * (cr P - dc P) ↔
        tauMStar P γP γG ≤ 1 / 4 + P.b1 / (4 * P.b0)) ∧
    (2 * P.b0 * (cr P - dc P) < (P.b0 - P.b1) * (γP + γG) ↔
        1 / 4 + P.b1 / (4 * P.b0) < tauMStar P γP γG) := by
          obtain ⟨hΩ1, hΩ2⟩ := hΩ
          have hb0 : 0 < P.b0 := hP.b0_pos
          have hb0' : P.b0 ≠ 0 := hb0.ne'
          have hD : 0 < γP - γG := by
            have h1 : (2 - P.b1 / P.b0) * γG - γP < γP - P.b1 * γG / P.b0 := lt_trans hΩ1 hΩ2
            have h2 : P.b1 * γG / P.b0 = P.b1 / P.b0 * γG := by ring
            rw [h2] at h1
            linarith
          have hDne : γP - γG ≠ 0 := hD.ne'
          have hcr : ∀ x y : ℝ, tauMStar P x y =
              (P.b0 * x - P.b1 * y - P.b0 * (cr P - dc P)) / (2 * P.b0 * (x - y)) := by
            intro x y; unfold tauMStar; ring_nf
          set d := cr P - dc P with hd
          set b0 := P.b0
          set b1 := P.b1
          have hdP : HasDerivAt (fun x => tauMStar P x γG)
              ((b0 * d - (b0 - b1) * γG) / (2 * b0 * (γP - γG) ^ 2)) γP := by
            have hf : (fun x => tauMStar P x γG) = fun x => (b0 * x - b1 * γG - b0 * d) / (2 * b0 * (x - γG)) := by
              funext x; exact hcr x γG
            rw [hf]
            have h1 : HasDerivAt (fun x : ℝ => b0 * x - b1 * γG - b0 * d) (b0 * 1) γP :=
              (((hasDerivAt_id γP).const_mul b0).sub_const _).sub_const _
            have h2 : HasDerivAt (fun x : ℝ => 2 * b0 * (x - γG)) (2 * b0 * 1) γP :=
              ((hasDerivAt_id γP).sub_const _).const_mul _
            have h3 := h1.div h2 (by positivity)
            refine h3.congr_deriv ?_
            rw [div_eq_div_iff (by positivity) (by positivity)]; ring
          have hdG : HasDerivAt (fun y => tauMStar P γP y)
              (((b0 - b1) * γP - b0 * d) / (2 * b0 * (γP - γG) ^ 2)) γG := by
            have hf : (fun y => tauMStar P γP y) = fun y => (b0 * γP - b1 * y - b0 * d) / (2 * b0 * (γP - y)) := by
              funext y; exact hcr γP y
            rw [hf]
            have h1 : HasDerivAt (fun y : ℝ => b0 * γP - b1 * y - b0 * d) (-(b1 * 1)) γG := by
              exact (((hasDerivAt_id' γG).const_mul b1).const_sub (b0 * γP)).sub_const (b0 * d)
            have h2 : HasDerivAt (fun y : ℝ => 2 * b0 * (γP - y)) (2 * b0 * (-1)) γG := by
              exact ((hasDerivAt_id' γG).const_sub γP).const_mul (2 * b0)
            have h3 := h1.div h2 (by positivity)
            refine h3.congr_deriv ?_
            rw [div_eq_div_iff (by positivity) (by positivity)]; ring
          have key : ∀ a Q : ℝ, 0 < Q → (0 ≤ a / Q ↔ 0 ≤ a) ∧ (a / Q < 0 ↔ a < 0) ∧
              (a / Q ≤ 0 ↔ a ≤ 0) ∧ (0 < a / Q ↔ 0 < a) := by
            intro a Q hQ
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [le_div_iff₀ hQ]; simp
            · rw [div_lt_iff₀ hQ]; simp
            · rw [div_le_iff₀ hQ]; simp
            · rw [lt_div_iff₀ hQ]; simp
          have hQ1 : 0 < 2 * b0 * (γP - γG) ^ 2 := by positivity
          have hQ2 : 0 < 2 * b0 * (γP - γG) := by positivity
          have hQ3 : 0 < 4 * b0 * (γP - γG) := by positivity
          have c1 : ∀ x, (1 - b1 / b0) * x = (b0 - b1) * x / b0 := by intro x; field_simp
          have cle : ∀ x, ((1 - b1 / b0) * x ≤ d ↔ (b0 - b1) * x ≤ b0 * d) := by
            intro x; rw [c1, div_le_iff₀ hb0]; constructor <;> intro h <;> linarith
          have clt : ∀ x, ((1 - b1 / b0) * x < d ↔ (b0 - b1) * x < b0 * d) := by
            intro x; rw [c1, div_lt_iff₀ hb0]; constructor <;> intro h <;> linarith
          have cge : ∀ x, (d ≤ (1 - b1 / b0) * x ↔ b0 * d ≤ (b0 - b1) * x) := by
            intro x; rw [c1, le_div_iff₀ hb0]; constructor <;> intro h <;> linarith
          have cgt : ∀ x, (d < (1 - b1 / b0) * x ↔ b0 * d < (b0 - b1) * x) := by
            intro x; rw [c1, lt_div_iff₀ hb0]; constructor <;> intro h <;> linarith
          have t1 : tauMStar P γP γG - 1 / 2 = ((b0 - b1) * γG - b0 * d) / (2 * b0 * (γP - γG)) := by
            rw [hcr]; field_simp; ring
          have t2 : tauMStar P γP γG - b1 / (2 * b0) = ((b0 - b1) * γP - b0 * d) / (2 * b0 * (γP - γG)) := by
            rw [hcr]; field_simp; ring
          have t3 : tauMStar P γP γG - (1 / 4 + b1 / (4 * b0)) =
              ((b0 - b1) * (γP + γG) - 2 * b0 * d) / (4 * b0 * (γP - γG)) := by
            rw [hcr]; field_simp; ring
          have e3 : deriv (fun x => tauMStar P x γG) γP - deriv (fun y => tauMStar P γP y) γG =
              (2 * b0 * d - (b0 - b1) * (γP + γG)) / (2 * b0 * (γP - γG) ^ 2) := by
            rw [hdP.deriv, hdG.deriv]; field_simp; ring
          rw [hdP.deriv, hdG.deriv] at e3 ⊢
          have s1 : ∀ u v : ℝ, (u ≤ v ↔ u - v ≤ 0) := fun u v => sub_nonpos.symm
          have s2 : ∀ u v : ℝ, (u < v ↔ u - v < 0) := fun u v => sub_neg.symm
          have s3 : ∀ u v : ℝ, (u ≤ v ↔ 0 ≤ v - u) := fun u v => sub_nonneg.symm
          have s4 : ∀ u v : ℝ, (u < v ↔ 0 < v - u) := fun u v => sub_pos.symm
          refine ⟨hdP.differentiableAt, hdG.differentiableAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro h; rw [cle] at h; rw [(key _ _ hQ1).1]; linarith
          · intro h; rw [cgt] at h; rw [(key _ _ hQ1).2.1]; linarith
          · rw [cle, s1 _ (1/2), t1, (key _ _ hQ2).2.2.1]; constructor <;> intro h <;> linarith
          · rw [cgt, s4 (1/2), t1, (key _ _ hQ2).2.2.2]; constructor <;> intro h <;> linarith
          · intro h; rw [clt] at h; rw [(key _ _ hQ1).2.1]; linarith
          · intro h; rw [cge] at h; rw [(key _ _ hQ1).1]; linarith
          · rw [clt, s2 _ (b1 / (2 * b0)), t2, (key _ _ hQ2).2.1]; constructor <;> intro h <;> linarith
          · rw [cge, s3 (b1 / (2 * b0)), t2, (key _ _ hQ2).1]; constructor <;> intro h <;> linarith
          · intro h; rw [s3, e3, (key _ _ hQ1).1]; linarith
          · intro h; rw [s2, e3, (key _ _ hQ1).2.1]; linarith
          · rw [s1 _ (1 / 4 + b1 / (4 * b0)), t3, (key _ _ hQ3).2.2.1]; constructor <;> intro h <;> linarith
          · rw [s4 (1 / 4 + b1 / (4 * b0)), t3, (key _ _ hQ3).2.2.2]; constructor <;> intro h <;> linarith

end PrideGuilt.Supplement

theorem solution : type_of% @PrideGuilt.Supplement.theorem_1_p2o_stage3 := @PrideGuilt.Supplement.theorem_1_p2o_stage3
