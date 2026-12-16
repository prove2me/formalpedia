-- Prove2me | Definitions.hex_1f.hex_5d.Def_Chemotaxis_Wiener_WeightedL1Complete
-- name    : Chemotaxis_Wiener_WeightedL1Complete
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:35:46.368792+00:00
-- url     : https://prove2.me/theorems/1f5de735-22dd-528b-913d-4c4d79921795
-- title:
--   Isometric identification and completeness of the weighted Wiener space
-- statement:
--   For $r\in\mathbb N$ and $n\in\mathbb Z$, the weight $w_r(n)=(1+|n|)^r$ is strictly positive and remains nonzero as a complex scalar. For every $z\in\mathbb C$, one has $|w_r(n)z|=w_r(n)|z|$. Thus a complex sequence has summable weighted magnitudes exactly when multiplication by the weight gives an ordinary $\ell^1(\mathbb Z)$ sequence. The forward and inverse maps are defined coefficientwise by
--   $$
--   (\Phi_r a)_n=w_r(n)a_n,\qquad (\Phi_r^{-1}g)_n=\frac{g_n}{w_r(n)}.
--   $$
--   They are mutually inverse, and the forward map satisfies $\|\Phi_r a\|_{\ell^1}=\|a\|_r$ and $\|\Phi_r a-\Phi_r b\|_{\ell^1}=\|a-b\|_r$ for weighted members $a$ and $b$.
--
--   The bijection identifies the weighted Wiener space isometrically with ordinary complex $\ell^1(\mathbb Z)$ and establishes that every Cauchy sequence converges in the weighted norm.
-- source:
--   Chemotaxis/Wiener/WeightedL1Complete.lean, lines 38-149, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_63.hex_43.Def_Chemotaxis_Wiener_WeightedL1Algebra
import Mathlib

set_option maxSynthPendingDepth 3

section
open scoped BigOperators NNReal ENNReal
namespace Chemotaxis.Wiener
namespace WA
variable {r : ℕ}
/-- The weight is strictly positive. -/
theorem wWeight_pos (r : ℕ) (n : ℤ) : 0 < wWeight r n := by
  have h1 : (0 : ℝ) < 1 + |(n : ℝ)| :=
    lt_of_lt_of_le one_pos (le_add_of_nonneg_right (abs_nonneg _))
  simpa [wWeight] using pow_pos h1 r
/-- The weight is nonzero as a complex number. -/
theorem wWeight_ne_zero (r : ℕ) (n : ℤ) : (wWeight r n : ℂ) ≠ 0 := by
  exact_mod_cast ne_of_gt (wWeight_pos r n)
/-- The pointwise cast-norm identity: `‖(wWeight r n:ℂ) * x‖ = wWeight r n * ‖x‖`. -/
theorem norm_wWeight_mul (r : ℕ) (n : ℤ) (x : ℂ) :
    ‖(wWeight r n : ℂ) * x‖ = wWeight r n * ‖x‖ := by
  rw [norm_mul, Complex.norm_of_nonneg (le_of_lt (wWeight_pos r n))]
/-- `p = 1` has `(1 : ℝ≥0∞).toReal = 1 > 0`. -/
theorem one_toReal_pos : (0 : ℝ) < ((1 : ℝ≥0∞).toReal) := by simp
/-- **Forward/backward membership translation.**
`Memℓp (fun n => (wWeight r n:ℂ)*a n) 1 ↔ MemW r a`. -/
theorem memellp_one_weighted_iff (r : ℕ) (a : ℤ → ℂ) :
    Memℓp (fun n => (wWeight r n : ℂ) * a n) (1 : ℝ≥0∞) ↔ MemW r a := by
  rw [memℓp_gen_iff one_toReal_pos]
  have htr : ((1 : ℝ≥0∞).toReal) = 1 := by simp
  rw [MemW]
  refine summable_congr (fun n => ?_)
  rw [htr, Real.rpow_one, norm_wWeight_mul]
/-- The weighted map sends a `MemW`-witnessed sequence to a member of `lp .. 1`. -/
theorem memellp_of_memW {a : ℤ → ℂ} (ha : MemW r a) :
    Memℓp (fun n => (wWeight r n : ℂ) * a n) (1 : ℝ≥0∞) :=
  (memellp_one_weighted_iff r a).mpr ha
/-- The unweighted/divided sequence of an `lp .. 1` element is in `MemW r`. -/
theorem memW_of_lp (g : lp (fun _ : ℤ => ℂ) 1) :
    MemW r (fun n => (g : ℤ → ℂ) n / (wWeight r n : ℂ)) := by
  refine (memellp_one_weighted_iff r (fun n => (g : ℤ → ℂ) n / (wWeight r n : ℂ))).mp ?_
  have hcongr : (fun n => (wWeight r n : ℂ) * ((g : ℤ → ℂ) n / (wWeight r n : ℂ)))
      = fun n => (g : ℤ → ℂ) n := by
    funext n
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self (wWeight_ne_zero r n), mul_one]
  rw [hcongr]
  exact lp.memℓp g
/-- The forward function `WA r → lp (fun _:ℤ=>ℂ) 1`. -/
noncomputable def toLpFun (a : WA r) : lp (fun _ : ℤ => ℂ) 1 :=
  ⟨fun n => (wWeight r n : ℂ) * a.toFun n, memellp_of_memW a.mem⟩
/-- The inverse function `lp (fun _:ℤ=>ℂ) 1 → WA r`. -/
noncomputable def ofLpFun (r : ℕ) (g : lp (fun _ : ℤ => ℂ) 1) : WA r :=
  ⟨fun n => (g : ℤ → ℂ) n / (wWeight r n : ℂ), memW_of_lp g⟩
@[simp] theorem toLpFun_coe (a : WA r) (n : ℤ) :
    (toLpFun a : ℤ → ℂ) n = (wWeight r n : ℂ) * a.toFun n := rfl
@[simp] theorem ofLpFun_toFun (r : ℕ) (g : lp (fun _ : ℤ => ℂ) 1) (n : ℤ) :
    (ofLpFun r g).toFun n = (g : ℤ → ℂ) n / (wWeight r n : ℂ) := rfl
/-- The weighted bijection between `WA r` and `lp (fun _:ℤ=>ℂ) 1`. -/
noncomputable def weightEquiv (r : ℕ) : WA r ≃ lp (fun _ : ℤ => ℂ) 1 where
  toFun := toLpFun
  invFun := ofLpFun r
  left_inv a := by
    apply WA.ext
    funext n
    rw [ofLpFun_toFun, toLpFun_coe, mul_comm, mul_div_assoc,
      div_self (wWeight_ne_zero r n), mul_one]
  right_inv g := by
    apply lp.ext
    funext n
    rw [toLpFun_coe, ofLpFun_toFun, mul_div_assoc', mul_comm, mul_div_assoc,
      div_self (wWeight_ne_zero r n), mul_one]
/-- The `lp`-`1` norm of `Φ a` equals `wNorm r a.toFun = ‖a‖`. -/
theorem norm_toLpFun (a : WA r) : ‖toLpFun a‖ = ‖a‖ := by
  rw [lp.norm_eq_tsum_rpow one_toReal_pos, norm_def, wNorm]
  have htr : ((1 : ℝ≥0∞).toReal) = 1 := by simp
  have hsum : (∑' n, ‖(toLpFun a : ℤ → ℂ) n‖ ^ ((1 : ℝ≥0∞).toReal))
      = ∑' n, wWeight r n * ‖a.toFun n‖ := by
    refine tsum_congr (fun n => ?_)
    rw [toLpFun_coe, htr, Real.rpow_one, norm_wWeight_mul]
  rw [hsum, htr, one_div_one, Real.rpow_one]
/-- `Φ` is an isometry: `dist (Φ a) (Φ b) = dist a b`. -/
theorem isometry_toLpFun : Isometry (toLpFun (r := r)) := by
  refine Isometry.of_dist_eq (fun a b => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : toLpFun a - toLpFun b = toLpFun (a - b) := by
    apply lp.ext
    funext n
    rw [lp.coeFn_sub, Pi.sub_apply, toLpFun_coe, toLpFun_coe, toLpFun_coe,
      sub_toFun, Pi.sub_apply, mul_sub]
  rw [hsub]
  exact norm_toLpFun (a - b)
/-- The weighted **isometric equivalence** `WA r ≃ᵢ lp (fun _:ℤ=>ℂ) 1`. -/
noncomputable def weightIsometryEquiv (r : ℕ) : WA r ≃ᵢ lp (fun _ : ℤ => ℂ) 1 where
  toEquiv := weightEquiv r
  isometry_toFun := isometry_toLpFun
/-- **`WA r` is a complete metric space** — completeness transfers from
`lp.completeSpace` through the weighted isometric equivalence. -/
noncomputable instance instCompleteSpace : CompleteSpace (WA r) :=
  (weightIsometryEquiv r).completeSpace_iff.mpr lp.completeSpace
end WA
end Chemotaxis.Wiener
end


