-- Prove2me | Definitions.hex_22.hex_94.Def_Moshchevitin2026_Defs
-- name    : Moshchevitin2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:01:34.492772+00:00
-- url     : https://prove2.me/theorems/229456cf-e375-5132-b76b-3442dcd6a1e9
-- title:
--   Distance to the nearest integer, |y|_D, D_j = b^(j!), the partial sums xi_j, lambda_j, x_j, P_j, alpha_1, alpha_2, eta_1, eta_2, c_b and the Theorem 2 numbers
-- statement:
--   nd x is the distance from x to the nearest integer. normD D y = D times nd(y/D). Dseq b j is D_j, equal to 1 for j <= 0 and to b^(j!) for j >= 1. xi b j is xi_j with xi_{-1} = xi_0 = 0 and xi_j = xi_{j-2} + 1/D_j. lam b j = D_{j-1} D_{j-2} / D_j. xseq b j y = nd(xi_j y - 1/2) and Pseq b j y = |y|_{D_j} x_j x_{j-1}. alpha1 b is the sum over k >= 0 of b^(-(2k+1)!), alpha2 b the sum over k >= 1 of b^(-(2k)!), eta_i = (1 + alpha_i)/2, cb b = (b-1)(b^3-b^2-1)/(8 b^4). eta1', eta2' and cb' are the numbers of Theorem 2.
-- source:
--   N. Moshchevitin, Disproof of the inhomogeneous version of Littlewood conjecture, arXiv:2612.15829 (2026), Sections 1 and 3, equations (2), (8), (11), (12)

import Mathlib

/-!
# Definitions for Moshchevitin (2026), "Disproof of the inhomogeneous version of
Littlewood conjecture", arXiv:2612.15829

Notation of the paper:
* `nd x` is `‖x‖ = min_{a ∈ ℤ} |x - a|`, the distance from `x` to the nearest integer;
* `normD D y` is `|y|_D = D ‖y / D‖`;
* `Dseq b j` is `D_j`, with `D_{-1} = D_0 = 1` and `D_j = b^{j!}` for `j ≥ 1` (equation (8));
* `xi b j` is `ξ_j`, with `ξ_{-1} = ξ_0 = 0` and `ξ_j = ξ_{j-2} + 1/D_j` (equation (11));
* `lam b j` is `λ_j = D_{j-1} D_{j-2} / D_j` (equation (8));
* `xseq b j y` is `x_j = ‖ξ_j y - 1/2‖` and `Pseq b j y` is `P_j = |y|_{D_j} x_j x_{j-1}`
  (equation (12));
* `alpha1`, `alpha2`, `eta1`, `eta2` are the numbers of equation (2), and `cb b` is `c_b`;
* `eta1'`, `eta2'`, `cb' b` are the numbers of Theorem 2.
Indices `j` are integers so that `j = -1` is available, as in the paper.
-/

namespace Moshchevitin2026

/-- `‖x‖`: the distance from `x` to the nearest integer. -/
noncomputable def nd (x : ℝ) : ℝ := |x - round x|

/-- `|y|_D = D ‖y / D‖`. -/
noncomputable def normD (D : ℕ) (y : ℝ) : ℝ := (D : ℝ) * nd (y / D)

/-- `D_j`: `D_{-1} = D_0 = 1`, `D_j = b^{j!}` for `j ≥ 1`. -/
def Dseq (b : ℕ) (j : ℤ) : ℕ := if j ≤ 0 then 1 else b ^ (j.toNat).factorial

/-- Auxiliary: `xiN b i = ξ_{i-1}`. -/
noncomputable def xiN (b : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | (i + 2) => xiN b i + 1 / (Dseq b ((i : ℤ) + 1) : ℝ)

/-- `ξ_j` for `j ≥ -1`: `ξ_{-1} = ξ_0 = 0`, `ξ_j = ξ_{j-2} + 1/D_j`. -/
noncomputable def xi (b : ℕ) (j : ℤ) : ℝ := xiN b (j + 1).toNat

/-- `λ_j = D_{j-1} D_{j-2} / D_j`. -/
noncomputable def lam (b : ℕ) (j : ℤ) : ℝ :=
  (Dseq b (j - 1) : ℝ) * Dseq b (j - 2) / Dseq b j

/-- `x_j = ‖ξ_j y - 1/2‖`. -/
noncomputable def xseq (b : ℕ) (j : ℤ) (y : ℝ) : ℝ := nd (xi b j * y - 1 / 2)

/-- `P_j = |y|_{D_j} x_j x_{j-1}`. -/
noncomputable def Pseq (b : ℕ) (j : ℤ) (y : ℝ) : ℝ :=
  normD (Dseq b j) y * xseq b j y * xseq b (j - 1) y

/-- `α_1 = ∑_{k ≥ 0} b^{-(2k+1)!}`. -/
noncomputable def alpha1 (b : ℕ) : ℝ := ∑' k : ℕ, ((b : ℝ) ^ (2 * k + 1).factorial)⁻¹

/-- `α_2 = ∑_{k ≥ 1} b^{-(2k)!}`, written with `k ↦ k + 1`. -/
noncomputable def alpha2 (b : ℕ) : ℝ := ∑' k : ℕ, ((b : ℝ) ^ (2 * k + 2).factorial)⁻¹

/-- `η_1 = (1 + α_1) / 2`. -/
noncomputable def eta1 (b : ℕ) : ℝ := (1 + alpha1 b) / 2

/-- `η_2 = (1 + α_2) / 2`. -/
noncomputable def eta2 (b : ℕ) : ℝ := (1 + alpha2 b) / 2

/-- `c_b = (b - 1)(b^3 - b^2 - 1) / (8 b^4)`. -/
noncomputable def cb (b : ℕ) : ℝ := ((b : ℝ) - 1) * ((b : ℝ) ^ 3 - (b : ℝ) ^ 2 - 1) / (8 * (b : ℝ) ^ 4)

/-- `η_1' = (1 + α_1)/2 + ∑_{k ≥ 1} b^{-2k (2k)!}`, written with `k ↦ k + 1`. -/
noncomputable def eta1' (b : ℕ) : ℝ :=
  (1 + alpha1 b) / 2 + ∑' k : ℕ, ((b : ℝ) ^ ((2 * k + 2) * (2 * k + 2).factorial))⁻¹

/-- `η_2' = (1 + α_2)/2 + ∑_{k ≥ 1} b^{-(2k+1)(2k+1)!}`, written with `k ↦ k + 1`. -/
noncomputable def eta2' (b : ℕ) : ℝ :=
  (1 + alpha2 b) / 2 + ∑' k : ℕ, ((b : ℝ) ^ ((2 * k + 3) * (2 * k + 3).factorial))⁻¹

/-- `c_b' = (b - 1)(b^3 - b^2 - 3) / (8 b^4)`. -/
noncomputable def cb' (b : ℕ) : ℝ := ((b : ℝ) - 1) * ((b : ℝ) ^ 3 - (b : ℝ) ^ 2 - 3) / (8 * (b : ℝ) ^ 4)

end Moshchevitin2026


