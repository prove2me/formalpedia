-- Prove2me | Definitions.hex_8f.hex_f7.Def_ConstructiveMOE_ConstructionB
-- name    : ConstructiveMOE_ConstructionB
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:31.235569+00:00
-- url     : https://prove2.me/theorems/8ff70194-d2e6-5d17-9af6-e4a45ffdcb38
-- title:
--   Appendix B construction: $G=SL_2(\mathbb Z/M\mathbb Z)^{\gamma\ell}$, $W_s$, $R$, $F$ (B.21), channels $\Psi$, $\Psi_0$, $Z_0$, $Q_1$, $b_1$, $A_\ell$, $B_\ell$
-- statement:
--   $M:=(16k^2)^{4m}$, $G:=SL_2(\mathbb Z/M\mathbb Z)^{\gamma\ell}$ (B.16)–(B.17), with $a_{j,\alpha,\beta}$ the $a_j$ of (3.2) in copy $(\alpha,\beta)$. $W_s:=\prod_\beta\lambda_G(a_{j_\beta,\alpha_\beta,\beta}^{\xi_\beta})$ (B.18), $T_A:=\sum_{s,t}A_{st}W_s^*W_t$, $L_v:=\sum_sv_sW_s$ (B.19),
--   $$R:=\sum_{A_q\in\mathcal N_h}\Big(\frac{T_{A_q}}L\Big)^{2m}+\sum_{v\in\mathcal M_h}\Big(\frac{L_v^*L_v}B\Big)^{2m},\qquad F:=(I+R)^{-1}\qquad(B.21).$$
--   $\Psi$ is the channel (1.6), $[\Psi(\rho)]_{st}=\frac1N\operatorname{Tr}(W_sF\rho FW_t^*)+\frac{\delta_{st}}N\operatorname{Tr}((I-F^2)\rho)$, and $[\Psi_0(\rho)]_{st}=\frac1N\operatorname{Tr}(W_s\rho W_t^*)$. $\rho_{12}=|\Omega_D\rangle\langle\Omega_D|$, $Z_0=(\Psi_0\otimes\Psi_0)(\rho_{12})$, $Q_1:=\frac{\gamma+1}{2\gamma}K^2-K+1$ (B.30), $b_1=(\frac1K,(\frac2{K^2})^{\times\frac{\gamma-1}{2\gamma}K^2},(\frac1{K^2})^{\times(\frac{K^2}\gamma-K)})$ (B.29). Finally $r=N(N-1)$, $\varepsilon:=\sqrt r/h$, $A_\ell:=1+\frac{L^2}{N(1-\varepsilon)^2}$, $B_\ell:=1+\frac B{(1-\varepsilon)^2}$ (B.24).
--
--   **Formalization Note** The sums in (B.21) run over the net points, as printed. $b_1$ is indexed by `Fin 1 ⊕ Fin ((γ−1)K²/(2γ)) ⊕ Fin (K²/γ − K)`; the natural-number divisions are exact since $K=2\gamma k$. $W_s$ is the ordered product over $\beta$.
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Appendix B.2, p. 16, (B.16)–(B.21); (1.6), p. 3; Proposition B.3, p. 17, (B.24); Proposition B.4, p. 17; Lemma B.5, p. 18, (B.29)–(B.30)

import Mathlib
import Definitions.hex_3c.hex_d9.Def_ConstructiveMOE_Damping
import Definitions.hex_2b.hex_d6.Def_ConstructiveMOE_FreePowers

open Matrix

/-!
# The Appendix B construction: `G = SL₂(Z/MZ)^{γℓ}`, `W_s`, `T_A`, `L_v`, `R`, `F`, `Ψ`, `Ψ₀`,
# the Bell input `ρ₁₂`, `Z₀`, `Q₁`, `b₁`, and the constants `ε`, `A_ℓ`, `B_ℓ`

Shou–Gorshkov, arXiv:2609.23946v2, Appendix B.2, p. 16, (B.16)–(B.21); (1.6), p. 3;
Proposition B.4, p. 17; Lemma B.5, p. 18, (B.29)–(B.30).

* For each copy `(α, β)` the generators `a_{j,α,β}` are the `a_j` of (3.2) reduced modulo
  `M := (16k²)^{4m}` (B.16), placed in coordinate `(β, α)` of `G := SL₂(Z/MZ)^{γℓ}` (B.17)
  (commuting across copies), `D = |G|`.
* `W_s := Π_{β=1}^ℓ λ_G(a_{j_β,α_β,β}^{ξ_β})` (B.18), with `λ_G` the left-regular representation
  by permutation matrices.
* `T_A := Σ_{s,t} A_st W_s* W_t`, `L_v := Σ_s v_s W_s` (B.19).
* `R := Σ_{A_q ∈ N_h} (T_{A_q}/L)^{2m} + Σ_{v ∈ M_h} (L_v* L_v / B)^{2m}`, `F := (I + R)^{−1}` (B.21):
  sums over the net points (the sets `N_h`, `M_h`), as printed.
* `Ψ` is the channel (1.6) `[Ψ(ρ)]_st = (1/N) Tr(W_s F ρ F W_t*) + (δ_st/N) Tr((I − F²)ρ)`;
  `Ψ₀` is `[Ψ₀(ρ)]_st = (1/N) Tr(W_s ρ W_t*)` (Proposition B.4, Lemma B.5).
* `ρ₁₂ = |Ω_D⟩⟨Ω_D|`, `Z₀ := (Ψ₀ ⊗ Ψ₀)(ρ₁₂)`.
* `Q₁ := ((γ + 1)/(2γ)) K² − K + 1` (B.30) and
  `b₁ = (1/K, (2/K²)^{× ((γ−1)/(2γ)) K²}, (1/K²)^{× (K²/γ − K)})` (B.29), a probability vector
  of length `Q₁`, indexed by `Fin 1 ⊕ Fin ((γ−1)K²/(2γ)) ⊕ Fin (K²/γ − K)` (the natural-number
  divisions are exact since `K = 2γk`).
* `r = N(N − 1)`, `ε := √r/h` (the radius of `N_h` and `M_h`, p. 16), `A_ℓ := 1 + L²/(N(1 − ε)²)`,
  `B_ℓ := 1 + B/(1 − ε)²` (B.24), Proposition B.3, p. 17.
-/

namespace ConstructiveMOE

noncomputable section

/-- `G := SL₂(Z/MZ)^{γℓ}`, `M = (16k²)^{4m}` (B.16)–(B.17). -/
abbrev GB (k γ ℓ m : ℕ) := Fin ℓ → Fin γ → SLmod k m

/-- `a_{j,α,β}`: the `a_j` of (3.2) mod `M` in coordinate `(β, α)` of `G` (p. 16); `j = i + 1`. -/
def aB {k γ ℓ m : ℕ} [NeZero k] (i : Fin k) (α : Fin γ) (β : Fin ℓ) : GB k γ ℓ m :=
  Pi.mulSingle β (Pi.mulSingle α (aMod k m i))

/-- `W_s := Π_{β=1}^ℓ λ_G(a_{j_β,α_β,β}^{ξ_β})` (B.18). -/
def Wtup (k γ ℓ m : ℕ) [NeZero k] (s : Tup k γ ℓ) : Matrix (GB k γ ℓ m) (GB k γ ℓ m) ℂ :=
  (List.ofFn fun β : Fin ℓ => lamG (aB (m := m) (s β).1 (s β).2.1 β ^ sgn (s β).2.2)).prod

/-- `T_A := Σ_{s,t} A_st W_s* W_t` (B.19). -/
def TAB (k γ ℓ m : ℕ) [NeZero k] (A : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ) :
    Matrix (GB k γ ℓ m) (GB k γ ℓ m) ℂ :=
  ∑ s, ∑ t, A s t • ((Wtup k γ ℓ m s)ᴴ * Wtup k γ ℓ m t)

/-- `L_v := Σ_s v_s W_s` (B.19). -/
def LvB (k γ ℓ m : ℕ) [NeZero k] (v : Tup k γ ℓ → ℂ) : Matrix (GB k γ ℓ m) (GB k γ ℓ m) ℂ :=
  ∑ s, v s • Wtup k γ ℓ m s

/-- `R := Σ_{A_q ∈ N_h} (T_{A_q}/L)^{2m} + Σ_{v ∈ M_h} (L_v* L_v / B)^{2m}` (B.21). -/
def RB (k γ ℓ m h : ℕ) [NeZero k] (L B : ℝ) : Matrix (GB k γ ℓ m) (GB k γ ℓ m) ℂ :=
  ∑ A ∈ netSet (Tup k γ ℓ) h, ((L : ℂ)⁻¹ • TAB k γ ℓ m A) ^ (2 * m) +
    ∑ v ∈ Mnet (Tup k γ ℓ) h, ((B : ℂ)⁻¹ • ((LvB k γ ℓ m v)ᴴ * LvB k γ ℓ m v)) ^ (2 * m)

/-- `F := (I + R)^{−1}` (B.21). -/
def FB (k γ ℓ m h : ℕ) [NeZero k] (L B : ℝ) : Matrix (GB k γ ℓ m) (GB k γ ℓ m) ℂ :=
  (1 + RB k γ ℓ m h L B)⁻¹

/-- The channel `Ψ : M_D(C) → M_N(C)` of (1.6),
`[Ψ(ρ)]_st = (1/N) Tr(W_s F ρ F W_t*) + (δ_st/N) Tr((I − F²)ρ)`, with the `F` of (B.21). -/
def Psi (k γ ℓ m h : ℕ) [NeZero k] (L B : ℝ) :
    Matrix (GB k γ ℓ m) (GB k γ ℓ m) ℂ → Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ :=
  dampedChannel (Wtup k γ ℓ m) (FB k γ ℓ m h L B)

/-- The undamped channel `[Ψ₀(ρ)]_st = (1/N) Tr(W_s ρ W_t*)` (Proposition B.4, Lemma B.5). -/
def Psi0 (k γ ℓ m : ℕ) [NeZero k] (ρ : Matrix (GB k γ ℓ m) (GB k γ ℓ m) ℂ) :
    Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ :=
  Matrix.of fun s t =>
    (Fintype.card (Tup k γ ℓ) : ℂ)⁻¹ * (Wtup k γ ℓ m s * ρ * (Wtup k γ ℓ m t)ᴴ).trace

/-- The Bell state `ρ₁₂ = |Ω_D⟩⟨Ω_D|`, `|Ω_D⟩ = D^{−1/2} Σ_g |g⟩ ⊗ |g⟩` in the group-element basis
(Proposition B.4). -/
def rho12 (k γ ℓ m : ℕ) [NeZero k] : Matrix (GB k γ ℓ m × GB k γ ℓ m) (GB k γ ℓ m × GB k γ ℓ m) ℂ :=
  pureState (bellVec (GB k γ ℓ m))

/-- `Z₀ := (Ψ₀ ⊗ Ψ₀)(ρ₁₂)` (Proposition B.4, Lemma B.5). -/
def Z0 (k γ ℓ m : ℕ) [NeZero k] : Matrix (Tup k γ ℓ × Tup k γ ℓ) (Tup k γ ℓ × Tup k γ ℓ) ℂ :=
  tensorMap (Psi0 k γ ℓ m) (Psi0 k γ ℓ m) (rho12 k γ ℓ m)

/-- `Q₁ := ((γ + 1)/(2γ)) K² − K + 1` (B.30). -/
def Q1 (k γ : ℕ) : ℝ :=
  ((γ : ℝ) + 1) / (2 * γ) * (Kpar k γ : ℝ) ^ 2 - Kpar k γ + 1

/-- The index set of `b₁`: one entry `1/K`, `(γ−1)K²/(2γ)` entries `2/K²`, `K²/γ − K` entries `1/K²`. -/
abbrev B1Index (k γ : ℕ) :=
  Fin 1 ⊕ Fin ((γ - 1) * Kpar k γ ^ 2 / (2 * γ)) ⊕ Fin (Kpar k γ ^ 2 / γ - Kpar k γ)

/-- `b₁ = (1/K, (2/K²)^{× ((γ−1)/(2γ))K²}, (1/K²)^{× (K²/γ − K)})` (B.29). -/
def b1 (k γ : ℕ) : B1Index k γ → ℝ
  | Sum.inl _ => 1 / (Kpar k γ : ℝ)
  | Sum.inr (Sum.inl _) => 2 / (Kpar k γ : ℝ) ^ 2
  | Sum.inr (Sum.inr _) => 1 / (Kpar k γ : ℝ) ^ 2

/-- `r = N(N − 1)` for the net `N_h` of `N × N` matrices (p. 16). -/
def rB (k γ ℓ : ℕ) : ℕ := Npar k γ ℓ * (Npar k γ ℓ - 1)

/-- The net radius `ε := √r/h` of `N_h` and `M_h` (p. 16). -/
def epsB (k γ ℓ h : ℕ) : ℝ := Real.sqrt (rB k γ ℓ : ℝ) / h

/-- `A_ℓ := 1 + L²/(N(1 − ε)²)` (B.24). -/
def Aell (k γ ℓ h : ℕ) (L : ℝ) : ℝ := 1 + L ^ 2 / ((Npar k γ ℓ : ℝ) * (1 - epsB k γ ℓ h) ^ 2)

/-- `B_ℓ := 1 + B/(1 − ε)²` (B.24). -/
def Bell (k γ ℓ h : ℕ) (B : ℝ) : ℝ := 1 + B / (1 - epsB k γ ℓ h) ^ 2

end

end ConstructiveMOE


