-- Prove2me | Definitions.hex_bf.hex_71.Def_BrandaoWitnessEnt_Teleportation
-- name    : BrandaoWitnessEnt_Teleportation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:58.233119+00:00
-- url     : https://prove2.me/theorems/bf714e3f-c28e-5132-ae7b-a613356569c7
-- title:
--   Maximally entangled and isotropic states, the state of Eq. (32), the trace norm, the single distance $\Delta$ (Eq. (59)), $d_{\min}$ (Eq. (64)) and the two-group split of Proposition 7
-- statement:
--   * $|\Phi^+\rangle=d^{-1/2}\sum_i|ii\rangle$ and $P^+=|\Phi^+\rangle\langle\Phi^+|$ on $\mathbb C^d\otimes\mathbb C^d$.
--   * Isotropic states $\rho_p=pP^++(1-p)I/d^2$ (Eq. (52)) and $\rho_F=\frac{1-F}{d^2-1}(I-P^+)+FP^+$ (p. 13).
--   * The state of Eq. (32): $(I-d(P^+)^{T_A})/(d^2-d)$.
--   * The trace norm $\|X\|_1=\sum_i\sqrt{\lambda_i(X^\dagger X)}$.
--   * The **single distance** (Eq. (59)): $\Delta(P^+,\rho)=\inf_\Lambda\|P^+_d-\Lambda(\rho)\|_1$ over trace-preserving separable channels $\Lambda$ from $\mathbb C^a\otimes\mathbb C^b$ into $\mathbb C^d\otimes\mathbb C^d$.
--   * The **minimal teleportation distance** $d_{\min}(\rho)=\frac{d}{d+1}\Delta(P^+,\rho)$ (Eq. (64)).
--   * For a $k$-party operator, $\rho^{1..m:(m+1)..k}$ is $\rho$ regrouped across the groups of parties $1..m$ and $m+1..k$. $D$ is the smaller of the two group dimensions.
--
--   **Formalization Note** The paper's infimum in (59) is over LOCC protocols. Separable channels contain them, so this $\Delta$ is at most the paper's; a lower bound on it therefore implies the paper's. Eq. (64) is a result of the Horodeckis quoted from [6]. It is used here as the definition of $d_{\min}$; the operational form (63) is not formalized. Parties are numbered from $0$ in Lean, so the group $1..m$ is $\{l:l<m\}$. The set in (59) is nonempty for $d\ge1$ (the channel that discards the input and prepares $|00\rangle$) and bounded below by $0$.
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, p. 6 (Eq. (32)), p. 10 (Eq. (52)), p. 11 (Eqs. (59), (64), Proposition 7), p. 13 (ρ_F)

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite
import Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-!
# Maximally entangled and isotropic states, the trace norm, the single distance `Δ` and the
# teleportation distance `d_min`

Brandão, arXiv:quant-ph/0503152v10: p. 6 (Eq. (32)), p. 10 (Eq. (52)), p. 11 (Eqs. (59),
(64), Proposition 7), p. 13 (the isotropic states `ρ_F`).

* `maxEntVec d = Φ⁺ = d^{-1/2} Σ_i |ii⟩` and `Pplus d = |Φ⁺⟩⟨Φ⁺|` on `ℂ^d ⊗ ℂ^d`.
* `isotropicP d p = p P⁺ + (1 − p) I/d²` (Eq. (52)); `isotropicF d F =
  (1 − F)/(d² − 1) (I − P⁺) + F P⁺` (p. 13).
* `antisymState d = (I − d (P⁺)^{T_A})/(d² − d)` (Eq. (32)).
* `traceNorm X = Σ_i √(λ_i(X†X))`, the trace norm `‖X‖₁`.
* `singleDistance d ρ = Δ(P⁺, ρ) = inf ‖P⁺_d − Λ(ρ)‖₁` over trace-preserving separable
  channels `Λ` into `ℂ^d ⊗ ℂ^d` (Eq. (59); the paper takes LOCC protocols, which are separable
  channels).
* `dmin d ρ = d/(d + 1) · Δ(P⁺, ρ)` (Eq. (64), the Horodecki relation quoted from [6], used as
  the definition of the minimal teleportation distance).
* For a `k`-party operator, `splitState m ρ` regroups the parties into the groups
  `1..m` (indices `l < m`) and `m+1..k` (Proposition 7), and `splitDim d m` is the smaller of the
  two group dimensions, `D`.
-/

/-- `Φ⁺ = d^{-1/2} Σ_i |i⟩|i⟩`. -/
noncomputable def maxEntVec (d : ℕ) : Fin d × Fin d → ℂ :=
  fun x => if x.1 = x.2 then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) else 0

/-- The maximally entangled state `P⁺ = |Φ⁺⟩⟨Φ⁺|` on `ℂ^d ⊗ ℂ^d`. -/
noncomputable def Pplus (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  vecMulVec (maxEntVec d) (star (maxEntVec d))

/-- Eq. (52): the isotropic state `ρ_p = p P⁺ + (1 − p) I/d²`. -/
noncomputable def isotropicP (d : ℕ) (p : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  p • Pplus d + ((1 - p) / (d : ℝ) ^ 2) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)

/-- p. 13: the isotropic state `ρ_F = (1 − F)/(d² − 1) (I − P⁺) + F P⁺`. -/
noncomputable def isotropicF (d : ℕ) (F : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((1 - F) / ((d : ℝ) ^ 2 - 1)) • ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - Pplus d) +
    F • Pplus d

/-- Eq. (32): `ρ = (I − d (P⁺)^{T_A})/(d² − d)`. -/
noncomputable def antisymState (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((d : ℝ) ^ 2 - d)⁻¹ •
    ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - (d : ℂ) • LyuNegativity.ptA (Pplus d))

/-- The trace norm `‖X‖₁ = Σ_i √(λ_i(X† X))`. -/
noncomputable def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  ∑ i, Real.sqrt ((posSemidef_conjTranspose_mul_self X).isHermitian.eigenvalues i)

/-- Eq. (59): the single distance `Δ(P⁺, ρ) = inf_Λ ‖P⁺_d − Λ(ρ)‖₁` over trace-preserving
separable channels `Λ` from `ℂ^a ⊗ ℂ^b` into `ℂ^d ⊗ ℂ^d`. -/
noncomputable def singleDistance {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (d : ℕ) (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ (N : ℕ) (A : Fin N → Matrix (Fin d) a ℂ) (B : Fin N → Matrix (Fin d) b ℂ),
    IsSepChannel A B ∧ x = traceNorm (Pplus d - sepChannel A B ρ)}

/-- Eq. (64): the minimal teleportation distance `d_min(ρ) = d/(d + 1) · Δ(P⁺, ρ)`. -/
noncomputable def dmin {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (d : ℕ) (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  ((d : ℝ) / (d + 1)) * singleDistance d ρ

/-- The regrouping `ℂ^{d_1} ⊗ … ⊗ ℂ^{d_k} ≃ (⊗_{l < m} ℂ^{d_l}) ⊗ (⊗_{l ≥ m} ℂ^{d_l})`
(parties `1..m` and `m+1..k` in the paper's 1-based numbering). -/
def splitEquiv {k : ℕ} (d : Fin k → ℕ) (m : ℕ) :
    Config d ≃ ((l : {l : Fin k // l.val < m}) → Fin (d l)) ×
      ((l : {l : Fin k // ¬ l.val < m}) → Fin (d l)) :=
  Equiv.piEquivPiSubtypeProd (fun l : Fin k => l.val < m) (fun l => Fin (d l))

/-- `ρ^{1..m:(m+1)..k}`: the `k`-party operator `ρ` as a bipartite operator across the split. -/
def splitState {k : ℕ} (d : Fin k → ℕ) (m : ℕ) (ρ : Op d) :
    Matrix (((l : {l : Fin k // l.val < m}) → Fin (d l)) ×
        ((l : {l : Fin k // ¬ l.val < m}) → Fin (d l)))
      (((l : {l : Fin k // l.val < m}) → Fin (d l)) ×
        ((l : {l : Fin k // ¬ l.val < m}) → Fin (d l))) ℂ :=
  Matrix.reindex (splitEquiv d m) (splitEquiv d m) ρ

/-- `D`, the smaller of the dimensions of the two groups `1..m` and `m+1..k`. -/
def splitDim {k : ℕ} (d : Fin k → ℕ) (m : ℕ) : ℕ :=
  min (Fintype.card ((l : {l : Fin k // l.val < m}) → Fin (d l)))
    (Fintype.card ((l : {l : Fin k // ¬ l.val < m}) → Fin (d l)))

end BrandaoWitnessEnt


