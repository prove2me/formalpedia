-- Prove2me | Definitions.hex_99.hex_49.Def_SampMinEnt_Splitting
-- name    : SampMinEnt_Splitting
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:12:06.920516+00:00
-- url     : https://prove2.me/theorems/99490419-67d6-58eb-be1c-c6d118f0dd9c
-- title:
--   Entropy splitting (Lemma 5.4, Corollary 5.5): projectors $P^\alpha_{BC}$, $Q^\alpha_{AD}$, split vectors $Q^\alpha_{AD}|\Psi\rangle$, thresholds $h_\alpha=h_0+\alpha\Delta/m$
-- statement:
--   For a vector $|\Psi_{ABCD}\rangle$ (indexed by $(a\times(b\times c))\times d$), a nonnegative $\sigma_C$, $m\in\mathbb N$ and reals $h_0,\dots,h_m$:
--
--   - $\rho_{ABC}=\operatorname{tr}_D|\Psi\rangle\langle\Psi|$; $H(A|BC)_\rho$, $H(AB|C)_{\rho/\sigma}$, $H(B|C)_{\rho/\sigma}$.
--   - $\mu_\alpha=2^{-h_\alpha}$ for $\alpha\in[m-1]$, $\mu_0=+\infty$, $\mu_m=-\infty$, and the interval $]\mu_\alpha,\mu_{\alpha-1}]$ (`splitInterval`, with $\alpha=i+1$ for `i : Fin m`).
--   - $\rho_{BC}/\sigma_C=\operatorname{tr}_{AD}(\sigma_C^{-1/2}|\Psi\rangle\langle\Psi|\sigma_C^{-1/2})$ and $\rho_{AD}/\sigma_C=\operatorname{tr}_{BC}(\sigma_C^{-1/2}|\Psi\rangle\langle\Psi|\sigma_C^{-1/2})$.
--   - $P^\alpha_{BC}=\sum_{\lambda\in]\mu_\alpha,\mu_{\alpha-1}]}|\lambda\rangle\langle\lambda|_{BC}$ and $Q^\alpha_{AD}=\sum_{\lambda\in]\mu_\alpha,\mu_{\alpha-1}]}|\lambda\rangle\langle\lambda|_{AD}$ over the Schmidt decomposition $\sigma_C^{-1/2}|\Psi\rangle=\sum_\lambda\sqrt\lambda|\lambda\rangle_{BC}|\lambda\rangle_{AD}$ (36): the spectral projectors of the two conditional operators onto $]\mu_\alpha,\mu_{\alpha-1}]\cap\,]0,\infty[$.
--   - $|\Psi^\alpha\rangle:=Q^\alpha_{AD}|\Psi\rangle$ (33).
--   - Corollary 5.5's thresholds $h_\alpha=h_0+\alpha\Delta/m$ with $h_0=H(B|C)_{\rho/\sigma}$, $h_0+\Delta=H(AB|C)_{\rho/\sigma}-H(A|BC)_\rho$, and the corresponding split vectors (`splitVec55`).
--
--   **Formalization Note** *Reading of (36).* A Schmidt decomposition has positive coefficients, so $P^\alpha$, $Q^\alpha$ exclude the kernels of the conditional operators (also for $\alpha=m$, whose interval contains $0$). This is the reading under which Remark 5.7 ($Q^\alpha_{AD}\le\mathrm{id}_{\operatorname{supp}\rho_{AD}}$) holds: with the kernel added to $Q^m$, Remark 5.7 fails for $A,B,C$ trivial, $D=\mathbb C^2$, $\Psi=|0\rangle$, $m=1$ ($Q^1=\mathrm{id}\not\le|0\rangle\langle0|$). The split vectors are the same under both readings. In `cor55h` the entropies are converted to reals; they are finite for $\Psi\neq0$ under the support assumption, and for $\Psi=0$ every projector is $0$, so every split vector is $0$ (the trivial splitting).
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 5.4 and proof, pp. 21-22, (33)-(36); Corollary 5.5 and proof, p. 23; Remark 5.7, p. 25

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Lemma 5.4 and its proof, pp. 21-22: "For any α ∈ [m−1], define
µ_α := 2^{−h_α}, and let µ_0 := ∞, µ_m := −∞. … Consider the Schmidt-decomposition
σ_C^{−1/2}|Ψ_ABCD⟩ = Σ_λ √λ |λ⟩_BC |λ⟩_AD (36) of the "conditional" state σ_C^{−1/2}|Ψ_ABCD⟩ (the sum
may include multiplicities). For every α ∈ [m], we define the projectors P^α_BC and Q^α_AD as
P^α_BC = Σ_{λ∈]µ_α, µ_{α−1}]} |λ⟩⟨λ|_BC, Q^α_AD = Σ_{λ∈]µ_α, µ_{α−1}]} |λ⟩⟨λ|_AD"; (33)
|Ψ^α_ABCD⟩ := Q^α_AD |Ψ_ABCD⟩; Corollary 5.5 and its proof, p. 23: "h_α = h_0 + α∆/m",
h_0 := H(B|C)_{ρ/σ}, h_m := H(AB|C)_{ρ/σ} − H(A|BC)_ρ; Remark 5.7, p. 25: "Q^α_AD projects onto an
eigenspace of the conditional operator tr_BC(σ_C^{−1/2}|Ψ_ABCD⟩⟨Ψ_ABCD|σ_C^{−1/2})".

A four-partite vector `|Ψ_ABCD⟩` is a function on `(a × (b × c)) × d`; `ρ_ABC` is a matrix on
`a × (b × c)`. The Schmidt vectors `|λ⟩_BC`, `|λ⟩_AD` with `λ > 0` are the eigenvectors with positive
eigenvalue of `ρ_BC/σ_C = tr_AD(σ^{−1/2}|Ψ⟩⟨Ψ|σ^{−1/2})` and of
`ρ_AD/σ_C = tr_BC(σ^{−1/2}|Ψ⟩⟨Ψ|σ^{−1/2})`, so `P^α`, `Q^α` are the spectral projectors of these
operators onto `]µ_α, µ_{α−1}] ∩ ]0, ∞[` (a Schmidt decomposition has positive coefficients only).
The index `α ∈ [m]` is `i : Fin m` with `α = i + 1`.
-/

namespace SampMinEnt

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- `ρ_ABC = tr_D |Ψ_ABCD⟩⟨Ψ_ABCD|`, an operator on `A ⊗ (B ⊗ C)`. -/
def stateABC (Ψ : (a × (b × c)) × d → ℂ) : Matrix (a × (b × c)) (a × (b × c)) ℂ :=
  ptraceRight (proj Ψ)

/-- `ρ_ABC` regrouped as an operator on `(A ⊗ B) ⊗ C`. -/
def stateAB_C (Ψ : (a × (b × c)) × d → ℂ) : Matrix ((a × b) × c) ((a × b) × c) ℂ :=
  (stateABC Ψ).submatrix (Equiv.prodAssoc a b c) (Equiv.prodAssoc a b c)

/-- `H(A|BC)_ρ` of `ρ = |Ψ⟩⟨Ψ|`. -/
noncomputable def entA_BC (Ψ : (a × (b × c)) × d → ℂ) : EReal := condEntSelf (stateABC Ψ)

/-- `H(AB|C)_{ρ/σ}` of `ρ = |Ψ⟩⟨Ψ|`. -/
noncomputable def entAB_C (Ψ : (a × (b × c)) × d → ℂ) (σ : Matrix c c ℂ) : EReal :=
  condEnt (stateAB_C Ψ) σ

/-- `H(B|C)_{ρ/σ}` of `ρ = |Ψ⟩⟨Ψ|` (computed on `ρ_BC = tr_A ρ_ABC`). -/
noncomputable def entB_C (Ψ : (a × (b × c)) × d → ℂ) (σ : Matrix c c ℂ) : EReal :=
  condEnt (ptraceLeft (stateABC Ψ)) σ

/-- `id_A ⊗ id_B ⊗ T_C ⊗ id_D`: an operator `T` on `C` acting on the four-partite space. -/
def opC (T : Matrix c c ℂ) : Matrix ((a × (b × c)) × d) ((a × (b × c)) × d) ℂ :=
  Matrix.of fun v w => if v.1.1 = w.1.1 ∧ v.1.2.1 = w.1.2.1 ∧ v.2 = w.2 then T v.1.2.2 w.1.2.2
    else 0

/-- `T_BC ⊗ id_AD`: an operator on `B ⊗ C` acting on the four-partite space. -/
def opBC (T : Matrix (b × c) (b × c) ℂ) : Matrix ((a × (b × c)) × d) ((a × (b × c)) × d) ℂ :=
  Matrix.of fun v w => if v.1.1 = w.1.1 ∧ v.2 = w.2 then T v.1.2 w.1.2 else 0

/-- `T_AD ⊗ id_BC`: an operator on `A ⊗ D` acting on the four-partite space. -/
def opAD (T : Matrix (a × d) (a × d) ℂ) : Matrix ((a × (b × c)) × d) ((a × (b × c)) × d) ℂ :=
  Matrix.of fun v w => if v.1.2 = w.1.2 then T (v.1.1, v.2) (w.1.1, w.2) else 0

/-- The "conditional" vector `σ_C^{−1/2} |Ψ_ABCD⟩`. -/
noncomputable def condVec (Ψ : (a × (b × c)) × d → ℂ) (σ : Matrix c c ℂ) :
    (a × (b × c)) × d → ℂ :=
  (opC (a := a) (b := b) (d := d) (invSqrt σ)) *ᵥ Ψ

/-- The conditional operator `ρ_BC/σ_C = tr_AD(σ_C^{−1/2} |Ψ⟩⟨Ψ| σ_C^{−1/2})`. -/
noncomputable def condOpBC (Ψ : (a × (b × c)) × d → ℂ) (σ : Matrix c c ℂ) :
    Matrix (b × c) (b × c) ℂ :=
  ptraceLeft (stateABC (condVec Ψ σ))

/-- The conditional operator `ρ_AD/σ_C = tr_BC(σ_C^{−1/2} |Ψ⟩⟨Ψ| σ_C^{−1/2})`. -/
noncomputable def condOpAD (Ψ : (a × (b × c)) × d → ℂ) (σ : Matrix c c ℂ) :
    Matrix (a × d) (a × d) ℂ :=
  Matrix.of fun p q => ∑ y : b, ∑ z : c,
    condVec Ψ σ ((p.1, (y, z)), p.2) * star (condVec Ψ σ ((q.1, (y, z)), q.2))

/-- The interval `]µ_α, µ_{α−1}]` for `α = i + 1 ∈ [m]`, with `µ_α = 2^{−h_α}` for `α ∈ [m−1]`,
`µ_0 = +∞` and `µ_m = −∞`. -/
noncomputable def splitInterval (m : ℕ) (h : ℕ → ℝ) (i : Fin m) : Set ℝ :=
  {t | (i.val + 1 = m ∨ (2 : ℝ) ^ (-h (i.val + 1)) < t) ∧ (i.val = 0 ∨ t ≤ (2 : ℝ) ^ (-h i.val))}

/-- `P^α_BC`: the sum of `|λ⟩⟨λ|_BC` over the Schmidt coefficients `λ ∈ ]µ_α, µ_{α−1}]` of (36),
i.e. the spectral projector of `ρ_BC/σ_C` onto `]µ_α, µ_{α−1}] ∩ ]0, ∞[`. -/
noncomputable def splitP (Ψ : (a × (b × c)) × d → ℂ) (σ : Matrix c c ℂ) (m : ℕ) (h : ℕ → ℝ)
    (i : Fin m) : Matrix (b × c) (b × c) ℂ :=
  specProj (condOpBC Ψ σ) (splitInterval m h i ∩ Set.Ioi 0)

/-- `Q^α_AD`: the sum of `|λ⟩⟨λ|_AD` over the Schmidt coefficients `λ ∈ ]µ_α, µ_{α−1}]` of (36),
i.e. the spectral projector of `ρ_AD/σ_C` onto `]µ_α, µ_{α−1}] ∩ ]0, ∞[`. -/
noncomputable def splitQ (Ψ : (a × (b × c)) × d → ℂ) (σ : Matrix c c ℂ) (m : ℕ) (h : ℕ → ℝ)
    (i : Fin m) : Matrix (a × d) (a × d) ℂ :=
  specProj (condOpAD Ψ σ) (splitInterval m h i ∩ Set.Ioi 0)

/-- The split vector `|Ψ^α_ABCD⟩ := Q^α_AD |Ψ_ABCD⟩` (33) for thresholds `h_0, …, h_m`. -/
noncomputable def splitVec (Ψ : (a × (b × c)) × d → ℂ) (σ : Matrix c c ℂ) (m : ℕ) (h : ℕ → ℝ)
    (i : Fin m) : (a × (b × c)) × d → ℂ :=
  (opAD (b := b) (c := c) (splitQ Ψ σ m h i)) *ᵥ Ψ

/-- The equally spaced thresholds of Corollary 5.5: `h_α = h_0 + α ∆/m` with
`h_0 = H(B|C)_{ρ/σ}` and `h_m = h_0 + ∆ = H(AB|C)_{ρ/σ} − H(A|BC)_ρ`. (For `Ψ = 0` all entropies
are `+∞` and every split vector is `0` whatever the thresholds.) -/
noncomputable def cor55h (Ψ : (a × (b × c)) × d → ℂ) (σ : Matrix c c ℂ) (m : ℕ) : ℕ → ℝ :=
  fun k => (entB_C Ψ σ).toReal +
    k * ((entAB_C Ψ σ - entA_BC Ψ).toReal - (entB_C Ψ σ).toReal) / m

/-- The split vectors of Corollary 5.5: `|Ψ^α⟩ = Q^α_AD |Ψ⟩` with the thresholds `cor55h`. -/
noncomputable def splitVec55 (Ψ : (a × (b × c)) × d → ℂ) (σ : Matrix c c ℂ) (m : ℕ)
    (i : Fin m) : (a × (b × c)) × d → ℂ :=
  splitVec Ψ σ m (cor55h Ψ σ m) i

end SampMinEnt


