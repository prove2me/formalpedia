-- Prove2me | Definitions.hex_e7.hex_43.Def_ChanTomoPT_TypeII
-- name    : ChanTomoPT_TypeII
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:09.10742+00:00
-- url     : https://prove2.me/theorems/e743949b-7411-5fa2-8863-c54dc75f506d
-- title:
--   Type II hard isometries $V_{\varepsilon,U}=V_0+\varepsilon U\Delta$ and $|\gamma_i\rangle$, $\Gamma_i$ (Section 4.2, Eqs. (40)-(43))
-- statement:
--   For $D>d$, $\varepsilon\in(0,1/2)$, a positive integer $d'\le\min\{d,D-d\}$: $V_0=\sqrt{1-\varepsilon^2}\sum_{i\le d'}|i\rangle_B\langle i|_A+\sum_{d'<i\le d}|i\rangle_B\langle i|_A$, $\Delta=\sum_{i\le d'}|d+i\rangle_B\langle i|_A$, $V_{\varepsilon,U}=V_0+\varepsilon U\Delta$, $U\in\mathbb U_{D-d}$ on the last $D-d$ coordinates (Eq. (40)); $|\gamma_i\rangle=\binom ni^{-1/2}\sum_{|S|=i}|V_0\rangle\!\rangle^{\otimes[n]\setminus S}\otimes|\Delta\rangle\!\rangle^{\otimes S}$ (Eq. (42)) and $\Gamma_i=\mathbb E_U[U^{\otimes n}|\gamma_i\rangle\langle\gamma_i|U^{\dagger\otimes n}]$ (Eq. (43)).
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Section 4.2.1, p. 32; Eqs. (41)-(43), p. 33

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_d0.hex_79.Def_ChanTomoPT_TypeI

open Matrix MeasureTheory

namespace ChanTomoPT

/-!
# Type II hard isometries (Section 4.2.1, Eq. (40); Eqs. (41)–(43))

Chen, Girardi, Oufkir, Yu, Zhang, arXiv:2604.17369v2, §4.2.1, p. 32 and §4.2.2, p. 33.

`H_A ≅ ℂ^d`, `H_B ≅ ℂ^D` with `D > d`, bases indexed from `0`, `ε ∈ (0, 1/2)` and a positive
integer `d′ ≤ min{d, D − d}`; these standing assumptions are hypotheses of the statements.
-/

/-- `V₀ = √(1−ε²) ∑_{i ≤ d′} |i⟩_B⟨i|_A + ∑_{d′ < i ≤ d} |i⟩_B⟨i|_A` (p. 32). -/
noncomputable def V0II (d D d' : ℕ) (ε : ℝ) : Matrix (Fin D) (Fin d) ℂ :=
  Matrix.of fun b a => if (b : ℕ) = a then
    (if (a : ℕ) < d' then (Real.sqrt (1 - ε ^ 2) : ℂ) else 1) else 0

/-- `Δ = ∑_{i ≤ d′} |d + i⟩_B⟨i|_A` (p. 32). -/
def DeltaII (d D d' : ℕ) : Matrix (Fin D) (Fin d) ℂ :=
  Matrix.of fun b a => if (b : ℕ) = d + a ∧ (a : ℕ) < d' then 1 else 0

/-- `U ∈ U_{D−d}` acting on `span{|d+1⟩_B, …, |D⟩_B}` (0-based: coordinates `d, …, D−1`) and
trivially on the first `d` coordinates, i.e. `I_d ⊕ U` (p. 32). -/
def embLast (d D : ℕ) (U : Matrix (Fin (D - d)) (Fin (D - d)) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun b b' => if h : d ≤ (b : ℕ) ∧ d ≤ (b' : ℕ) then
      U ⟨b - d, by omega⟩ ⟨b' - d, by omega⟩
    else if b = b' then 1 else 0

/-- The Type II isometry `V_{ε,U} = V₀ + ε U Δ`, `U ∈ U_{D−d}` (Eq. (40), p. 32). -/
noncomputable def VII (d D d' : ℕ) (ε : ℝ) (U : Matrix (Fin (D - d)) (Fin (D - d)) ℂ) :
    Matrix (Fin D) (Fin d) ℂ :=
  V0II d D d' ε + (ε : ℂ) • (embLast d D U * DeltaII d D d')

/-- `|γ_i⟩ = (n choose i)^{−1/2} ∑_{|S| = i} |M₀⟩⟩^{⊗[n]∖S} ⊗ |M₁⟩⟩^{⊗S}` for two operators
`M₀, M₁`. -/
noncomputable def gammaIOf {d D n : ℕ} (i : ℕ) (M₀ M₁ : Matrix (Fin D) (Fin d) ℂ) :
    (Fin n → Fin d × Fin D) → ℂ :=
  fun x => ((Real.sqrt (n.choose i))⁻¹ : ℂ) *
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = i),
      prodVec S M₀ M₁ x

/-- `|γ_i⟩ = (n choose i)^{−1/2} ∑_{S ⊆ [n], |S| = i} |V₀⟩⟩^{⊗[n]∖S} ⊗ |Δ⟩⟩^{⊗S}`
(Eq. (42), p. 33). -/
noncomputable def gammaII (d D d' n : ℕ) (ε : ℝ) (i : ℕ) : (Fin n → Fin d × Fin D) → ℂ :=
  gammaIOf i (V0II d D d' ε) (DeltaII d D d')

/-- `Γ_i = E_{U∼U_{D−d}}[U^{⊗n} |γ_i⟩⟨γ_i| U^{†⊗n}]`, `U` acting as `I_d ⊕ U` on every `H_{B,j}`
(Eq. (43), p. 33). The Haar expectation is entrywise. -/
noncomputable def GammaII (d D d' n : ℕ) (ε : ℝ) (i : ℕ) :
    Matrix (Fin n → Fin d × Fin D) (Fin n → Fin d × Fin D) ℂ :=
  Matrix.of fun x y => ∫ U, outerVec (gammaIOf (n := n) i
      (embLast d D (U : Matrix (Fin (D - d)) (Fin (D - d)) ℂ) * V0II d D d' ε)
      (embLast d D (U : Matrix (Fin (D - d)) (Fin (D - d)) ℂ) * DeltaII d D d')) x y
    ∂QAdvFew.PoQOracle.Supplement.haarU (Fin (D - d))

end ChanTomoPT


