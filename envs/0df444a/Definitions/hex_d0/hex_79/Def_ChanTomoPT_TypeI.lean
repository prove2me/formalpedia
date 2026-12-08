-- Prove2me | Definitions.hex_d0.hex_79.Def_ChanTomoPT_TypeI
-- name    : ChanTomoPT_TypeI
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:46.78708+00:00
-- url     : https://prove2.me/theorems/d0795339-48f1-52e7-bb2d-529b1ff612e1
-- title:
--   Type I hard isometries $V_{\varepsilon,U}=V_0+\varepsilon U\Delta U^\dagger$ and $|\gamma_S\rangle$, $\Gamma_S$ (Section 4.1, Eqs. (28)-(31))
-- statement:
--   For $D\ge d\ge2$, $\varepsilon\in(0,1/2)$, $d'=2\lfloor d/2\rfloor$: $V_0=\sqrt{1-\varepsilon^2}\sum_{i\le d'}|i\rangle_B\langle i|_A(+|d\rangle_B\langle d|_A$ if $d$ is odd$)$, $\Delta=i(\sum_{i\le\lfloor d/2\rfloor}-\sum_{\lfloor d/2\rfloor<i\le d'})|i\rangle_B\langle i|_A$, $V_{\varepsilon,U}=V_0+\varepsilon U\Delta U^\dagger$ for $U\in\mathbb U_{d'}$ acting on the first $d'$ basis vectors (Eq. (28)); $|\gamma_S\rangle=|V_0\rangle\!\rangle^{\otimes[n]\setminus S}\otimes|\Delta\rangle\!\rangle^{\otimes S}$ (Eq. (30)) and $\Gamma_S=\mathbb E_U[(U\otimes U^*)^{\otimes n}|\gamma_S\rangle\langle\gamma_S|(U^\dagger\otimes U^T)^{\otimes n}]$ (Eq. (31)); $|V\rangle\!\rangle^{\otimes n}$.
--
--   **Formalization Note** Bases are 0-based; the standing assumptions are hypotheses of the statements.
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Section 4.1.1, p. 27; Eqs. (29)-(31), pp. 28-29

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_59.hex_2e.Def_ChanTomoPT_Comb

open Matrix MeasureTheory

namespace ChanTomoPT

/-!
# Type I hard isometries (Section 4.1.1, Eq. (28); Eqs. (29)–(31))

Chen, Girardi, Oufkir, Yu, Zhang, arXiv:2604.17369v2, §4.1.1, p. 27 and §4.1.2, pp. 28–29.

`H_A ≅ ℂ^d`, `H_B ≅ ℂ^D` with `D ≥ d ≥ 2`, bases indexed `0, …, d−1` and `0, …, D−1` (the paper's
`|1⟩, …` shifted by one), `ε ∈ (0, 1/2)`, `d′ = 2⌊d/2⌋`. The paper's standing assumptions
`D ≥ d ≥ 2`, `ε ∈ (0, 1/2)` are hypotheses of the statements; the definitions are total.
-/

/-- `d′ = 2⌊d/2⌋`. -/
def dPrime (d : ℕ) : ℕ := 2 * (d / 2)

/-- `V₀ = √(1−ε²) ∑_{i ≤ d′} |i⟩_B⟨i|_A (+ |d⟩_B⟨d|_A if d is odd)` (p. 27). -/
noncomputable def V0I (d D : ℕ) (ε : ℝ) : Matrix (Fin D) (Fin d) ℂ :=
  Matrix.of fun b a => if (b : ℕ) = a then
    (if (a : ℕ) < dPrime d then (Real.sqrt (1 - ε ^ 2) : ℂ) else 1) else 0

/-- `Δ = i(∑_{i ≤ ⌊d/2⌋} |i⟩_B⟨i|_A − ∑_{⌊d/2⌋ < i ≤ d′} |i⟩_B⟨i|_A)`, `i` the imaginary unit
(p. 27). -/
def DeltaI (d D : ℕ) : Matrix (Fin D) (Fin d) ℂ :=
  Matrix.of fun b a => if (b : ℕ) = a then
    (if (a : ℕ) < d / 2 then Complex.I else if (a : ℕ) < dPrime d then -Complex.I else 0) else 0

/-- A unitary `U ∈ U_k` acting on the first `k` basis vectors of `ℂ^m` and trivially on the
others (the paper's identification of `U ∈ U_{d′}` as an operator on `H_A` or `H_B`, p. 27). -/
def embFirst {k : ℕ} (m : ℕ) (U : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun b b' => if h : (b : ℕ) < k ∧ (b' : ℕ) < k then U ⟨b, h.1⟩ ⟨b', h.2⟩
    else if b = b' then 1 else 0

/-- The Type I isometry `V_{ε,U} = V₀ + ε U Δ U†` for `U ∈ U_{d′}` (Eq. (28), p. 27). -/
noncomputable def VI (d D : ℕ) (ε : ℝ) (U : Matrix (Fin (dPrime d)) (Fin (dPrime d)) ℂ) :
    Matrix (Fin D) (Fin d) ℂ :=
  V0I d D ε + (ε : ℂ) • (embFirst D U * DeltaI d D * (embFirst d U)ᴴ)

/-- `⊗_{i∈[n]∖S} |M₀⟩⟩ ⊗ ⊗_{i∈S} |M₁⟩⟩` on `⊗_{j=1}^n (H_{A,j} ⊗ H_{B,j})`, where
`|M⟩⟩ = ∑_a M|a⟩ ⊗ |a⟩`; a basis vector is `x : Fin n → Fin d × Fin D` (input, output). -/
def prodVec {d D n : ℕ} (S : Finset (Fin n)) (M₀ M₁ : Matrix (Fin D) (Fin d) ℂ) :
    (Fin n → Fin d × Fin D) → ℂ :=
  fun x => ∏ i, (if i ∈ S then M₁ else M₀) (x i).2 (x i).1

/-- `|V⟩⟩^{⊗n}` on `⊗_j (H_{A,j} ⊗ H_{B,j})`. -/
def vecPow {d D : ℕ} (V : Matrix (Fin D) (Fin d) ℂ) (n : ℕ) : (Fin n → Fin d × Fin D) → ℂ :=
  fun x => ∏ i, V (x i).2 (x i).1

/-- The rank-one operator `|v⟩⟨v|`. -/
def outerVec {X : Type} (v : X → ℂ) : Matrix X X ℂ :=
  Matrix.of fun x y => v x * star (v y)

/-- `|γ_S⟩ = |V₀⟩⟩^{⊗[n]∖S} ⊗ |Δ⟩⟩^{⊗S}` (Eq. (30), p. 28). -/
noncomputable def gammaS (d D n : ℕ) (ε : ℝ) (S : Finset (Fin n)) : (Fin n → Fin d × Fin D) → ℂ :=
  prodVec S (V0I d D ε) (DeltaI d D)

/-- `Γ_S = E_{U∼U_{d′}}[(U ⊗ U^*)^{⊗n} |γ_S⟩⟨γ_S| (U† ⊗ Uᵀ)^{⊗n}]`, `U` acting on `H_{B,j}` and
`U^*` on `H_{A,j}` (Eq. (31), p. 29).

**Formalization Note.** `(U ⊗ U^*)|M⟩⟩ = |U M U†⟩⟩`, so `(U ⊗ U^*)^{⊗n}|γ_S⟩` is `prodVec S`
of `U V₀ U†` and `U Δ U†`. The Haar expectation is entrywise. -/
noncomputable def GammaS (d D n : ℕ) (ε : ℝ) (S : Finset (Fin n)) :
    Matrix (Fin n → Fin d × Fin D) (Fin n → Fin d × Fin D) ℂ :=
  Matrix.of fun x y => ∫ U, outerVec (prodVec S
      (embFirst D (U : Matrix (Fin (dPrime d)) (Fin (dPrime d)) ℂ) * V0I d D ε *
        (embFirst d (U : Matrix (Fin (dPrime d)) (Fin (dPrime d)) ℂ))ᴴ)
      (embFirst D (U : Matrix (Fin (dPrime d)) (Fin (dPrime d)) ℂ) * DeltaI d D *
        (embFirst d (U : Matrix (Fin (dPrime d)) (Fin (dPrime d)) ℂ))ᴴ)) x y
    ∂QAdvFew.PoQOracle.Supplement.haarU (Fin (dPrime d))

end ChanTomoPT


