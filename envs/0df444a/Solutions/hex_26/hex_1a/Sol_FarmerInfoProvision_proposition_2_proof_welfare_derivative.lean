-- Prove2me | solution 1 for FarmerInfoProvision.proposition_2_proof_welfare_derivative
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:40.426715+00:00
-- url     : https://prove2.me/submissions/7268c5a4-3e91-42be-8084-a1a060a76802

import Mathlib
import Definitions.hex_f9.hex_3f.Def_FarmerInfoProvision_totalWelfare
import Definitions.hex_dd.hex_c4.Def_FarmerInfoProvision_OmegaN
import Definitions.hex_0a.hex_d2.Def_FarmerInfoProvision_OmegaD

open FarmerInfoProvision

-- The private-signal term has a removable singularity at γ = 0.
private lemma private_variance (α γ x : ℝ) (hα : 0 < α) :
    (γ * x) ^ 2 * (1 / α + 1 / γ) = γ * (α + γ) / α * x ^ 2 := by
  by_cases hγ : γ = 0
  · simp [hγ]
  field_simp
  ring

-- Separate the common intercept and collect the two variance terms over Ψ².
private lemma welfare_form (a b c n s α β γ : ℝ) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    totalWelfare a b c n s α β γ =
      let p := 2 * α + γ
      let e := p ^ 2 + β * (4 * α + 3 * γ) + γ * p
      n * b * coefA0 a b c n ^ 2 +
        (n * γ * (α + γ) / α * (p * s + (p + 2 * β)) ^ 2 +
          4 * β * s * (e + γ * p * s)) / Psi n s α β γ ^ 2 / b := by
  unfold totalWelfare profitInformed profitUninformed coefA1 coefA2 coefB1
  generalize coefA0 a b c n = A
  generalize Psi n s α β γ = z
  rw [mul_assoc γ (2 * α + γ) (s + 1)]
  simp only [mul_div_assoc γ, private_variance α γ _ hα]
  by_cases hz : z = 0
  · simp [hz]
    ring
  field_simp
  ring

-- After differentiating, both quadratic terms in the new numerator cancel.
private lemma deriv_quadratic (C k m p v e f r d b t : ℝ) (hb : 0 < b) (hz : r * t + d ≠ 0) :
    HasDerivAt (fun s => C + (k * (p * s + v) ^ 2 + m * s * (e + f * s)) /
      (r * s + d) ^ 2 / b)
      ((2 * k * (p * t + v) * (p * d - v * r) + m * (e * d + t * (2 * f * d - e * r))) /
        (b * (r * t + d) ^ 3)) t := by
  have hs := hasDerivAt_id' t
  have h₁ := (((hs.const_mul p).add_const v).fun_pow 2).const_mul k
  have h₂ := (hs.const_mul m).fun_mul ((hs.const_mul f).const_add e)
  have h₃ := ((hs.const_mul r).add_const d).fun_pow 2
  refine ((((h₁.fun_add h₂).fun_div h₃ (pow_ne_zero 2 hz)).div_const b).const_add C).congr_deriv ?_
  norm_num
  field_simp
  ring

theorem solution {n : ℕ} (hn : 4 ≤ n) {a b c α β γ t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (ht : 0 < t) :
    HasDerivAt (fun s => totalWelfare a b c (n : ℝ) s α β γ)
      (OmegaN (n : ℝ) t α β γ / OmegaD b (n : ℝ) t α β γ) t := by
  clear ha -- The parameter a occurs only in the constant intercept.
  let p := 2 * α + γ
  let v := p + 2 * β
  let e := p ^ 2 + β * (4 * α + 3 * γ) + γ * p
  let q := p + n * γ
  let r := p * q + 4 * α * β
  let d := v * q
  have hΨ (s : ℝ) : Psi n s α β γ = r * s + d := by
    unfold Psi
    dsimp [d, r, q, v, p]
    ring
  have hz : r * t + d ≠ 0 := by
    rw [← hΨ]
    unfold Psi
    positivity
  have hd : OmegaD b n t α β γ = b * (r * t + d) ^ 3 := by
    rw [← hΨ]
    unfold OmegaD Psi
    congr 2
    ring
  simp only [welfare_form a b c n _ α β γ hb hα hβ, hΨ, hd]
  refine (deriv_quadratic (n * b * coefA0 a b c n ^ 2) (n * γ * (α + γ) / α)
    (4 * β) p v e (γ * p) r d b t hb hz).congr_deriv ?_
  congr 1
  have hdet : p * d - v * r = -4 * α * β * v := by
    dsimp [d, r]
    ring
  rw [hdet]
  calc
    _ = 4 * β * (e * d + t * (2 * (γ * p) * d - e * r) -
        2 * n * γ * (α + γ) * (p * t + v) * v) := by
      field_simp
      ring
    _ = OmegaN n t α β γ := by
      unfold OmegaN
      dsimp [e, d, r, q, v, p]
      ring
