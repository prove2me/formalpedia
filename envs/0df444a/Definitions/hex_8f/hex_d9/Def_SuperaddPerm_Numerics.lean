-- Prove2me | Definitions.hex_8f.hex_d9.Def_SuperaddPerm_Numerics
-- name    : SuperaddPerm_Numerics
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:22.484658+00:00
-- url     : https://prove2.me/theorems/8fd9d762-f155-508d-87c2-8c3e4d77d448
-- title:
--   The numerical instance of Section 4.4: $\vartheta_d$, $\lambda^{\sharp,T}$, $E_{k,t}(T)$, $T_{\rm NA}$, $H_{\rm Bell}$, $N_{\rm NA}$ and the $\mathbb F_{197^2}$-Weyl phase family (185)
-- statement:
--   - $\vartheta_d=d(\log d+\log\log d+5)$ (Eq. (177)).
--   - $\lambda^{\sharp,T}(\sigma)$: from the nonincreasing eigenvalue vector $(\lambda_1,\dots,\lambda_k)$ of $\sigma$, move $\min\{T,1-\lambda_1\}$ units of mass to the first coordinate and remove the same mass successively from the smallest coordinates (p. 27); $E_{k,t}(T)=\min_{\sigma\in K_{k,t}}H(\lambda^{\sharp,T}(\sigma))$ (Eq. (182)).
--   - $T_{\rm NA}=44259/50000000$ (Eq. (186)); $H_{\rm Bell}=H\big(\tfrac5{39}\psi^+_{195}+\tfrac{34}{39}I_{195^2}/195^2\big)$ (Eq. (187)); $N_{\rm NA}=1+\big\lceil1529673402\cdot680695\cdot(100088497/88497)^{38024}\cdot151^8\cdot714917836^9\big\rceil$ (Eq. (197)).
--   - The phase family (185) for $k=195$, $m=39$, $\ell=197$: $\mathbb F_{197^2}=\mathbb F_{197}(\sqrt2)$, $W(x+y\sqrt2)=X_{197}^xZ_{197}^y$, $A_\alpha=a+b\sqrt2$, $B_\beta=c+d\sqrt2$ (residues of $\mathbb Z_{195}$, $\mathbb Z_{39}$ read in $\{0,\dots,194\}$, $\{0,\dots,38\}\subset\mathbb F_{197}$), $R_{\alpha,\beta}=W(A_\alpha B_\beta)$.
--
--   **Formalization Note** The $j$-th coordinate of $\lambda^{\sharp,T}$ ($j\ge2$) is written in closed form as $\min(\lambda_j,\max(0,\lambda_j+\dots+\lambda_k-d))$, $d=\min\{T,1-\lambda_1\}$, which is the result of removing $d$ successively from the smallest coordinates. The nonincreasing order is Mathlib's antitone `eigenvalues₀`. $N_{\rm NA}$ is the natural-number ceiling of an explicit positive rational. In (185), $A_\alpha B_\beta=(ac+2bd)+(ad+bc)\sqrt2$, so $R_{\alpha,\beta}=X^{ac+2bd}Z^{ad+bc}$ with exponents mod 197.
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Eq. (177), p. 26; Section 4.4, Eqs. (182)-(197), pp. 27-29

import Definitions.hex_78.hex_8b.Def_SuperaddPerm_Construction

/-!
# The numerical instance of Section 4.4

B. Lovitz and P. Wu, arXiv:2608.25961v2, Sections 4.3-4.4, pp. 26-29, (177), (182)-(197).

* `ϑ_d = d (log d + log log d + 5)` (177);
* `λ♯,T(σ)`: from the nonincreasing eigenvalue vector `(λ₁, …, λ_k)` of `σ`, move
  `d = min{T, 1 − λ₁}` units of mass to the first coordinate and remove the same mass successively
  from the smallest coordinates; the `j`-th coordinate (`j ≥ 2`) becomes
  `min(λ_j, max(0, λ_j + ⋯ + λ_k − d))` (p. 27). `E_{k,t}(T) = min_{σ ∈ K_{k,t}} H(λ♯,T(σ))` (182);
* the phase family (185) on `ℂ^197`: `F_{197²} = F_197(√2)`, `W(x + y√2) = X^x Z^y`,
  `A_α = a + b√2`, `B_β = c + d√2`, `R_{α,β} = W(A_α B_β)`, where
  `(a + b√2)(c + d√2) = (ac + 2bd) + (ad + bc)√2` and `a, b ∈ {0, …, 194}`, `c, d ∈ {0, …, 38}`
  are read in `F_197`;
* `T_NA = 44259/50000000` (186), `H_Bell` (187) and the integer `N_NA` (197).
-/

noncomputable section

namespace SuperaddPerm

open Matrix

/-- `ϑ_d = d (log d + log log d + 5)` (p. 26, (177)), natural logarithm. -/
def vartheta (d : ℕ) : ℝ :=
  d * (Real.log d + Real.log (Real.log d) + 5)

/-- The entropy `H(λ♯,T)` of the vector `λ♯,T` built from a nonincreasing probability vector `L`
(p. 27): the first coordinate becomes `λ₁ + d`, `d = min{T, 1 − λ₁}`, and the `(j+2)`-th
coordinate becomes `min(λ_{j+2}, max(0, λ_{j+2} + ⋯ + λ_k − d))` (mass removed successively from the
smallest coordinates). -/
def sharpEntropy (L : List ℝ) (T : ℝ) : ℝ :=
  match L with
  | [] => 0
  | a :: rest =>
    Real.negMulLog (a + min T (1 - a)) +
      ((List.range rest.length).map fun j =>
        Real.negMulLog (min (rest.getD j 0) (max 0 ((rest.drop j).sum - min T (1 - a))))).sum

/-- `E_{k,t}(T) = min_{σ ∈ K_{k,t}} H(λ♯,T(σ))` (p. 27, (182)); the eigenvalues of `σ` are listed in
nonincreasing order (`Matrix.IsHermitian.eigenvalues₀` is antitone). -/
def EkT (k : ℕ) (t T : ℝ) : ℝ :=
  sInf ((fun σ : Matrix (Fin k) (Fin k) ℂ =>
    if h : σ.IsHermitian then sharpEntropy (List.ofFn h.eigenvalues₀) T else 0) '' Kbody k t)

/-- `T_NA = 44259/50000000 = 0.00088518` (p. 28, (186)). -/
def TNA : ℝ := 44259 / 50000000

/-- `H_Bell = H((5/39) ψ⁺_195 + (34/39) I_{195²}/195²)` (p. 28, (187)). -/
def HBell : ℝ := WolfAreaLaw.entropy (rhoKT 195 (5 / 39))

/-- `N_NA = 1 + ⌈1529673402 · 680695 · (100088497/88497)^38024 · 151^8 · 714917836^9⌉` (p. 29, (197)),
the ceiling of an explicit positive rational. -/
def NNA : ℕ :=
  1 + ⌈(1529673402 * 680695 * (100088497 / 88497 : ℚ) ^ 38024 * 151 ^ 8 * 714917836 ^ 9 : ℚ)⌉₊

/-- The `F_{197²}`-Weyl phase family (185): `R_{α,β} = W(A_α B_β) = X_197^{x} Z_197^{y}` with
`x = ac + 2bd`, `y = ad + bc` (mod 197), `α = (a, b) ∈ ℤ_195²`, `β = (c, d) ∈ ℤ_39²` (p. 27). -/
def R185 : Theta 195 39 → Matrix (Fin 197) (Fin 197) ℂ :=
  fun ξ =>
    weyl 197
      ⟨(ξ.1.1.val * ξ.2.1.val + 2 * ξ.1.2.val * ξ.2.2.val) % 197, Nat.mod_lt _ (by norm_num)⟩
      ⟨(ξ.1.1.val * ξ.2.2.val + ξ.1.2.val * ξ.2.1.val) % 197, Nat.mod_lt _ (by norm_num)⟩

end SuperaddPerm


