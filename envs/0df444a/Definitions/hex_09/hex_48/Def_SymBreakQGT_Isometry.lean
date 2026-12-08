-- Prove2me | Definitions.hex_09.hex_48.Def_SymBreakQGT_Isometry
-- name    : SymBreakQGT_Isometry
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:19:28.934137+00:00
-- url     : https://prove2.me/theorems/09486bca-812a-5977-8488-ef563097bdf9
-- title:
--   Exact isometry W_λ, D_ζ, Z_F, Φ₀, coherent states, ρ_{λ,0}, b_{λ,n}, ω_λ, P_{λ,M}, U_{λ,n}, Schur–Weyl data and the channels T_n, S_n
-- statement:
--   # The exact isometry `W_λ`, the Gaussian description of typical blocks, and the channels `T_n`, `S_n`
--
--   Yamaguchi–Tajima, arXiv:2609.11926v3, Definition J.38, Eqs. (J.272)-(J.291), (J.320)-(J.332),
--   Definitions K.1, K.3 (SM pp. 82-98, PDF 92-108).
--
--   Coordinates: `ρ₀ = diag(μ)` in its fixed eigenbasis (the standard basis of `ℂ^D`, `μ` antitone).
--   `F_{≤N} ⊗ E_λ` sits in the coordinate space indexed by `FIdx = FTIdx × SlotIdx λ`, where
--   `FTIdx μ N = Σ_{k≤N} (Fin k → J)` labels the tensor words of `⊕_{k≤N} K_hor^{⊗k}` (Fock vectors are
--   symmetric tensors, `Π_k|X⟩ = e^{−‖X‖²/2} X^{⊗k}/√k!`).
--
--   * `projMat S` — the orthogonal projector onto a subspace of `ℂ^ι`; `PH`, `PE`, `Pdom` — onto `H_λ`,
--     `E_λ` and `F_{≤N} ⊗ E_λ = ⊕_{k≤N} Sym^k K_hor ⊗ E_λ`.
--   * `Jmat μ λ N` — the matrix of `J_{λ,≤N}` (J.119); `Wmat μ λ N = J (G|_{dom})^{−1/2}` — the exact isometry
--     `W_λ` (Definition J.38), `G = J†J` compressed to `F_{≤N} ⊗ E_λ` (identity on the complement).
--   * `Psym`, `projLeT M` (`P_{≤M}`), `vacT` (`|0⟩⟨0|`), `DzetaT` (`D^{≤N}_ζ`, `d_ζ e_{kl} = (μ_l/μ_k) e_{kl}`,
--     (J.272)-(J.273)), `ZF` (`Tr D_ζ`), `Phi0T` (`Φ₀ = Z_F^{−1} D_ζ` restricted to `F_{≤N}`), `cohT X` (`|X⟩`),
--     `cohLe N M X` (`P_{≤M}|X⟩`), `cohHat N M X` (`|X̂⟩ = t_X^{−1/2} P_{≤M}|X⟩`, (J.323)), all in tensor
--     coordinates.
--   * `cLam` (`c_λ = Π_{a∈A₊} ζ_a^{|λ(a)|}`), `Zlam` (`Tr π_λ(ρ₀)`), `rhoLam0` (`ρ_{λ,0}`), `bLam`
--     (`b_{λ,n}`, (J.289)), `omegaE` (`ω_λ = I_{E_λ}/dim E_λ` and `ω^{H_λ}_λ = P_{E_λ}/dim E_λ`, (J.290)),
--     `PlamM` (`P_{λ,M}`, (J.291)), `Ulam n X` (`U_{λ,n}(X) = π_λ(U_n(X))`), `rhoLamZ` (`ρ_{λ,Z,n}`).
--   * `numToTens`, `tensToNum` — the identification of number states `|x⟩` with normalized symmetric
--     tensors; `ptrE` — the partial trace over `E_λ`.
--   * `IsSchurWeylData μ n V` — a unitary identification `H^{⊗n} ≅ ⊕_λ H_λ ⊗ K_λ` intertwining `X^{⊗n}` with
--     `π_λ(X) ⊗ I` (Fact I.7, (I.54)), `dim K_λ = dimV λ`; `Tn`, `Sn` — the channels of Definitions K.1, K.3.
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Definition J.38, Eqs. (J.272)-(J.291), (J.320)-(J.332), Definitions K.1, K.3, SM pp. 82-98

import Mathlib
import Definitions.hex_cf.hex_3f.Def_SymBreakQGT_Excitation
import Definitions.hex_85.hex_52.Def_SymBreakQGT_FockTools
import Definitions.hex_03.hex_d7.Def_SymBreakQGT_Cutoff

/-!
# The exact isometry `W_λ`, the Gaussian description of typical blocks, and the channels `T_n`, `S_n`

Yamaguchi–Tajima, arXiv:2609.11926v3, Definition J.38, Eqs. (J.272)-(J.291), (J.320)-(J.332),
Definitions K.1, K.3 (SM pp. 82-98, PDF 92-108).

Coordinates: `ρ₀ = diag(μ)` in its fixed eigenbasis (the standard basis of `ℂ^D`, `μ` antitone).
`F_{≤N} ⊗ E_λ` sits in the coordinate space indexed by `FIdx = FTIdx × SlotIdx λ`, where
`FTIdx μ N = Σ_{k≤N} (Fin k → J)` labels the tensor words of `⊕_{k≤N} K_hor^{⊗k}` (Fock vectors are
symmetric tensors, `Π_k|X⟩ = e^{−‖X‖²/2} X^{⊗k}/√k!`).

* `projMat S` — the orthogonal projector onto a subspace of `ℂ^ι`; `PH`, `PE`, `Pdom` — onto `H_λ`,
  `E_λ` and `F_{≤N} ⊗ E_λ = ⊕_{k≤N} Sym^k K_hor ⊗ E_λ`.
* `Jmat μ λ N` — the matrix of `J_{λ,≤N}` (J.119); `Wmat μ λ N = J (G|_{dom})^{−1/2}` — the exact isometry
  `W_λ` (Definition J.38), `G = J†J` compressed to `F_{≤N} ⊗ E_λ` (identity on the complement).
* `Psym`, `projLeT M` (`P_{≤M}`), `vacT` (`|0⟩⟨0|`), `DzetaT` (`D^{≤N}_ζ`, `d_ζ e_{kl} = (μ_l/μ_k) e_{kl}`,
  (J.272)-(J.273)), `ZF` (`Tr D_ζ`), `Phi0T` (`Φ₀ = Z_F^{−1} D_ζ` restricted to `F_{≤N}`), `cohT X` (`|X⟩`),
  `cohLe N M X` (`P_{≤M}|X⟩`), `cohHat N M X` (`|X̂⟩ = t_X^{−1/2} P_{≤M}|X⟩`, (J.323)), all in tensor
  coordinates.
* `cLam` (`c_λ = Π_{a∈A₊} ζ_a^{|λ(a)|}`), `Zlam` (`Tr π_λ(ρ₀)`), `rhoLam0` (`ρ_{λ,0}`), `bLam`
  (`b_{λ,n}`, (J.289)), `omegaE` (`ω_λ = I_{E_λ}/dim E_λ` and `ω^{H_λ}_λ = P_{E_λ}/dim E_λ`, (J.290)),
  `PlamM` (`P_{λ,M}`, (J.291)), `Ulam n X` (`U_{λ,n}(X) = π_λ(U_n(X))`), `rhoLamZ` (`ρ_{λ,Z,n}`).
* `numToTens`, `tensToNum` — the identification of number states `|x⟩` with normalized symmetric
  tensors; `ptrE` — the partial trace over `E_λ`.
* `IsSchurWeylData μ n V` — a unitary identification `H^{⊗n} ≅ ⊕_λ H_λ ⊗ K_λ` intertwining `X^{⊗n}` with
  `π_λ(X) ⊗ I` (Fact I.7, (I.54)), `dim K_λ = dimV λ`; `Tn`, `Sn` — the channels of Definitions K.1, K.3.
-/

noncomputable section

open Matrix
open scoped ComplexOrder

attribute [local instance] Classical.propDecidable

namespace SymBreakQGT

open OneHalfDeFinetti

variable {D : ℕ}

/-- The standard orthonormal basis of `ℂ^D` (the fixed eigenbasis of `ρ₀`). -/
def stdONB (D : ℕ) : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)) :=
  EuclideanSpace.basisFun (Fin D) ℂ

/-- `ρ₀ = diag(μ)`. -/
def rho0diag (μ : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal fun i => (μ i : ℂ)

/-- The orthogonal projector onto a subspace of `ℂ^ι`. -/
def projMat {ι : Type} [Fintype ι] [DecidableEq ι] (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    Matrix ι ι ℂ :=
  Matrix.toEuclideanLin.symm (S.starProjection : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι).toLinearMap

/-- A subspace of `ι → ℂ` viewed in `EuclideanSpace ℂ ι`. -/
def toEuc {ι : Type} [Fintype ι] (S : Submodule ℂ (ι → ℂ)) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  S.map (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap

/-- The orthogonal projector onto `H_λ`. -/
def PH (lam : Fin D → ℕ) : Matrix (SlotIdx lam) (SlotIdx lam) ℂ := projMat (toEuc (Hlam lam))

/-- The orthogonal projector `P_{E_λ}` onto `E_λ`. -/
def PE (μ : Fin D → ℝ) (lam : Fin D → ℕ) : Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  projMat (toEuc (Elam μ lam))

/-- `dim E_λ`. -/
def dimE (μ : Fin D → ℝ) (lam : Fin D → ℕ) : ℕ := Module.finrank ℂ (Elam μ lam)

/-- Tensor words of `⊕_{k≤N} K_hor^{⊗k}`. -/
abbrev FTIdx (μ : Fin D → ℝ) (N : ℕ) : Type := Σ k : Fin (N + 1), (Fin k → JMode μ)

/-- Coordinates of `(⊕_{k≤N} K_hor^{⊗k}) ⊗ H^{⊗n}`. -/
abbrev FIdx (μ : Fin D → ℝ) (lam : Fin D → ℕ) (N : ℕ) : Type := FTIdx μ N × SlotIdx lam

/-- `F_{≤N} ⊗ E_λ` inside the coordinate space. -/
def DomN (μ : Fin D → ℝ) (lam : Fin D → ℕ) (N : ℕ) : Submodule ℂ (EuclideanSpace ℂ (FIdx μ lam N)) :=
  Submodule.span ℂ {v | InFockE μ lam (fun (k : Fin (N + 1)) α x => v (⟨k, α⟩, x))}

/-- The orthogonal projector onto `F_{≤N} ⊗ E_λ`. -/
def Pdom (μ : Fin D → ℝ) (lam : Fin D → ℕ) (N : ℕ) : Matrix (FIdx μ lam N) (FIdx μ lam N) ℂ :=
  projMat (DomN μ lam N)

/-- The matrix of `J_{λ,≤N}`: `(k, α, y) ↦ (k!)^{−1/2} C(e_{α₁}) ⋯ C(e_{α_k}) e_y` (J.118)-(J.119). -/
def Jmat (μ : Fin D → ℝ) (lam : Fin D → ℕ) (N : ℕ) : Matrix (SlotIdx lam) (FIdx μ lam N) ℂ :=
  Matrix.of fun x a => ((Real.sqrt (Nat.factorial a.1.1) : ℂ)⁻¹) * chainC μ lam a.1.2 x a.2

/-- `W_λ = J_{λ,≤N} G_{λ,N}^{−1/2}` (Definition J.38), `G` the Gram operator on `F_{≤N} ⊗ E_λ`. -/
def Wmat (μ : Fin D → ℝ) (lam : Fin D → ℕ) (N : ℕ) : Matrix (SlotIdx lam) (FIdx μ lam N) ℂ :=
  Jmat μ lam N * hermFun (fun t => t ^ (-(1 / 2 : ℝ)))
    (Pdom μ lam N * (Jmat μ lam N)ᴴ * Jmat μ lam N * Pdom μ lam N + (1 - Pdom μ lam N)) *
    Pdom μ lam N

/-- The symmetrizer `⊕_k P^{(k)}_sym` on tensor words. -/
def Psym (μ : Fin D → ℝ) (N : ℕ) : Matrix (FTIdx μ N) (FTIdx μ N) ℂ :=
  Matrix.of fun a b => if h : (a.1 : ℕ) = b.1 then
    ((Nat.factorial a.1 : ℂ)⁻¹) * ((Finset.univ.filter fun σ : Equiv.Perm (Fin a.1) =>
      b.2 ∘ Fin.cast h = a.2 ∘ σ).card : ℂ) else 0

/-- `P_{≤M}` on tensor words. -/
def projLeT (μ : Fin D → ℝ) (N M : ℕ) : Matrix (FTIdx μ N) (FTIdx μ N) ℂ :=
  Matrix.diagonal fun a => if (a.1 : ℕ) ≤ M then 1 else 0

/-- The Fock vacuum projector `|0⟩⟨0|`. -/
def vacT (μ : Fin D → ℝ) (N : ℕ) : Matrix (FTIdx μ N) (FTIdx μ N) ℂ :=
  Matrix.diagonal fun a => if (a.1 : ℕ) = 0 then 1 else 0

/-- `q_j = ζ_{b_j}/ζ_{a_j} = μ_l/μ_k` for `j = (k, l)`. -/
def qRatio {μ : Fin D → ℝ} (j : JMode μ) : ℝ := μ j.1.2 / μ j.1.1

/-- `D^{≤N}_ζ = ⊕_{k≤N} d_ζ^{⊗k}|_{Sym^k}` (J.273). -/
def DzetaT (μ : Fin D → ℝ) (N : ℕ) : Matrix (FTIdx μ N) (FTIdx μ N) ℂ :=
  Psym μ N * Matrix.diagonal (fun a => ((∏ i, qRatio (a.2 i) : ℝ) : ℂ)) * Psym μ N

/-- `Z_F = Tr D_ζ = Σ_{m ∈ ℕ^D} Π_j q_j^{m_j}` (J.288). -/
def ZF (μ : Fin D → ℝ) : ℝ := ∑' x : JMode μ → ℕ, ∏ j, qRatio j ^ x j

/-- `P_{≤N} Φ₀ P_{≤N}` in tensor coordinates, `Φ₀ = Z_F^{−1} D_ζ`. -/
def Phi0T (μ : Fin D → ℝ) (N : ℕ) : Matrix (FTIdx μ N) (FTIdx μ N) ℂ :=
  ((ZF μ : ℂ)⁻¹) • DzetaT μ N

/-- The (untruncated) coherent state components `Π_k|X⟩ = e^{−‖X‖²/2} X^{⊗k}/√k!`, `k ≤ N`. -/
def cohT (μ : Fin D → ℝ) (N : ℕ) (x : JMode μ → ℂ) : FTIdx μ N → ℂ :=
  fun a => (Real.exp (-(khorNorm x) ^ 2 / 2) : ℂ) * (∏ i, x (a.2 i)) /
    (Real.sqrt (Nat.factorial a.1) : ℂ)

/-- `P_{≤M}|X⟩` (inside `F_{≤N}`, `M ≤ N`). -/
def cohLe (μ : Fin D → ℝ) (N M : ℕ) (x : JMode μ → ℂ) : FTIdx μ N → ℂ :=
  fun a => if (a.1 : ℕ) ≤ M then cohT μ N x a else 0

/-- `|X̂⟩ = t_X^{−1/2} P_{≤M}|X⟩`, `t_X = ‖P_{≤M}|X⟩‖²` (J.323) (inside `F_{≤N}`, `M ≤ N`). -/
def cohHat (μ : Fin D → ℝ) (N M : ℕ) (x : JMode μ → ℂ) : FTIdx μ N → ℂ :=
  ((Real.sqrt (∑ a, ‖cohLe μ N M x a‖ ^ 2) : ℂ)⁻¹) • cohLe μ N M x

/-- `A ⊗ B` on `FIdx`. -/
def fockOpE {μ : Fin D → ℝ} {lam : Fin D → ℕ} {N : ℕ} (A : Matrix (FTIdx μ N) (FTIdx μ N) ℂ)
    (B : Matrix (SlotIdx lam) (SlotIdx lam) ℂ) : Matrix (FIdx μ lam N) (FIdx μ lam N) ℂ :=
  Matrix.kroneckerMap (· * ·) A B

/-- The partial trace over the `E_λ` (ambient `H^{⊗n}`) factor. -/
def ptrE {μ : Fin D → ℝ} {lam : Fin D → ℕ} {N : ℕ} (M : Matrix (FIdx μ lam N) (FIdx μ lam N) ℂ) :
    Matrix (FTIdx μ N) (FTIdx μ N) ℂ :=
  Matrix.of fun a b => ∑ x, M (a, x) (b, x)

/-- `c_λ = Π_{a∈A₊} ζ_a^{|λ(a)|} = Π_{μ_i > 0} μ_i^{λ_i}`. -/
def cLam (μ : Fin D → ℝ) (lam : Fin D → ℕ) : ℝ := ∏ i, if 0 < μ i then μ i ^ lam i else 1

/-- `π_λ(ρ₀)` on `H_λ` (compressed to `H_λ`). -/
def piRho0 (μ : Fin D → ℝ) (lam : Fin D → ℕ) : Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  PH lam * cellPow lam (rho0diag μ) * PH lam

/-- `Z_λ = Tr π_λ(ρ₀)` (I.61). -/
def Zlam (μ : Fin D → ℝ) (lam : Fin D → ℕ) : ℝ := (piRho0 μ lam).trace.re

/-- `ρ_{λ,0} = Z_λ^{−1} π_λ(ρ₀)` (I.61). -/
def rhoLam0 (μ : Fin D → ℝ) (lam : Fin D → ℕ) : Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  ((Zlam μ lam : ℂ)⁻¹) • piRho0 μ lam

/-- `b_{λ,n} = c_λ Z_F dim E_λ / Z_λ` (J.289). -/
def bLam (μ : Fin D → ℝ) (lam : Fin D → ℕ) : ℝ := cLam μ lam * ZF μ * dimE μ lam / Zlam μ lam

/-- `ω_λ = I_{E_λ}/dim E_λ` and `ω^{H_λ}_λ = P_{E_λ}/dim E_λ` (J.290) (the same ambient matrix). -/
def omegaE (μ : Fin D → ℝ) (lam : Fin D → ℕ) : Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  ((dimE μ lam : ℂ)⁻¹) • PE μ lam

/-- `P_{λ,M} = W_λ (P_{≤M} ⊗ I_{E_λ}) W_λ†` (J.291). -/
def PlamM (μ : Fin D → ℝ) (lam : Fin D → ℕ) (N M : ℕ) : Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  Wmat μ lam N * fockOpE (projLeT μ N M) (PE μ lam) * (Wmat μ lam N)ᴴ

/-- `U_{λ,n}(X) = π_λ(exp(n^{−1/2} K(X)))`. -/
def Ulam (μ : Fin D → ℝ) (lam : Fin D → ℕ) (n : ℕ) (x : JMode μ → ℂ) :
    Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  cellPow lam (unitaryN n (Kgen μ (stdONB D) x))

/-- `ρ_{λ,Z,n} = U_{λ,n}(Z) ρ_{λ,0} U_{λ,n}(Z)†` (I.62). -/
def rhoLamZ (μ : Fin D → ℝ) (lam : Fin D → ℕ) (n : ℕ) (z : JMode μ → ℂ) :
    Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  Ulam μ lam n z * rhoLam0 μ lam * (Ulam μ lam n z)ᴴ

/-- The occupation numbers of a tensor word. -/
def cnt {μ : Fin D → ℝ} {k : ℕ} (α : Fin k → JMode μ) : JMode μ → ℕ :=
  fun j => (Finset.univ.filter fun i => α i = j).card

/-- The coefficient `(Π_j x_j!/k!)^{1/2}` of `e_α` in the normalized symmetric tensor of `|x⟩`. -/
def symCoef {μ : Fin D → ℝ} {k : ℕ} (α : Fin k → JMode μ) : ℝ :=
  Real.sqrt ((∏ j, (Nat.factorial (cnt α j) : ℝ)) / Nat.factorial k)

/-- A number-basis operator `O` on `F_{≤N}` in tensor coordinates: `Σ_{x,y} O_{xy} |t_x⟩⟨t_y|`. -/
def numToTens (μ : Fin D → ℝ) (N : ℕ) (O : Matrix (JMode μ → ℕ) (JMode μ → ℕ) ℂ) :
    Matrix (FTIdx μ N) (FTIdx μ N) ℂ :=
  Matrix.of fun a b => O (cnt a.2) (cnt b.2) * (symCoef a.2 : ℂ) * (symCoef b.2 : ℂ)

/-- A tensor-coordinate operator on `F_{≤N}` in the number basis, `⟨t_x| A |t_y⟩` (zero above `N`). -/
def tensToNum (μ : Fin D → ℝ) (N : ℕ) (A : Matrix (FTIdx μ N) (FTIdx μ N) ℂ) :
    Matrix (JMode μ → ℕ) (JMode μ → ℕ) ℂ :=
  Matrix.of fun x y => ∑ a, ∑ b, if cnt a.2 = x ∧ cnt b.2 = y then
    (symCoef a.2 : ℂ) * (symCoef b.2 : ℂ) * A a b else 0

/-- `B(X) = a†(X) − a(X)` on tensor words `≤ N` (truncated at `N`):
`(a†(X))_{(k+1,α'),(k,α)} = (k+1)^{−1/2} Σ_i [α' ∖ i = α] x_{α'_i}`,
`(a(X))_{(k,β),(k+1,α)} = √(k+1) x̄_{α₁} [α ∖ 1 = β]`. -/
def bOpT (μ : Fin D → ℝ) (N : ℕ) (x : JMode μ → ℂ) : Matrix (FTIdx μ N) (FTIdx μ N) ℂ :=
  Matrix.of fun a b =>
    (if h : (a.1 : ℕ) = b.1 + 1 then
      ((Real.sqrt (b.1 + 1 : ℝ) : ℂ)⁻¹) * ∑ i : Fin (b.1 + 1),
        (if (fun t : Fin b.1 => a.2 (Fin.cast h.symm (i.succAbove t))) = b.2 then
          x (a.2 (Fin.cast h.symm i)) else 0)
    else 0) -
    (if h : (b.1 : ℕ) = a.1 + 1 then
      (Real.sqrt (a.1 + 1 : ℝ) : ℂ) * (if (fun t : Fin a.1 => b.2 (Fin.cast h.symm t.succ)) = a.2 then
        star (x (b.2 (Fin.cast h.symm 0))) else 0)
    else 0)

/-- Schur–Weyl data (Fact I.7, (I.54)): for every `λ ⊢ n` an isometry
`V_λ : H_λ ⊗ ℂ^{dim K_λ} → H^{⊗n}` (zero on the complement of `H_λ`), with orthogonal ranges summing
to `H^{⊗n}`, intertwining `π_λ(X) ⊗ I` with `X^{⊗n}`. -/
def IsSchurWeylData (n : ℕ)
    (V : ∀ lam : Fin D → ℕ, Matrix (Fin n → Fin D) (SlotIdx lam × Fin (dimV lam)) ℂ) : Prop :=
  (∀ lam, lam ∉ Par n D → V lam = 0) ∧
  (∀ lam ∈ Par n D, (V lam)ᴴ * V lam = Matrix.kroneckerMap (· * ·) (PH lam) 1) ∧
  (∑ lam ∈ Par n D, V lam * (V lam)ᴴ = 1) ∧
  (∀ lam ∈ Par n D, ∀ X : Matrix (Fin D) (Fin D) ℂ,
    ShadowTomography.UpperBound.tensorPow X n * V lam =
      V lam * Matrix.kroneckerMap (· * ·) (cellPow lam X) 1)

/-- The partial trace over `K_λ` of `V_λ† σ V_λ` (i.e. `Tr_{K_λ}(Π_λ σ Π_λ)` on `H_λ`). -/
def ptrK {n : ℕ} (lam : Fin D → ℕ) (V : Matrix (Fin n → Fin D) (SlotIdx lam × Fin (dimV lam)) ℂ)
    (σ : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ) : Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  Matrix.of fun x y => ∑ t, ((V)ᴴ * σ * V) (x, t) (y, t)

/-- The Fock vacuum `|0⟩⟨0|` in the number basis. -/
def vacNum (μ : Fin D → ℝ) : Matrix (JMode μ → ℕ) (JMode μ → ℕ) ℂ :=
  Matrix.of fun x y => if x = 0 ∧ y = 0 then 1 else 0

/-- `A_λ(σ) = Tr_{E_λ}(W_λ† σ W_λ) + Tr((I − W_λW_λ†)σ)|0⟩⟨0|` (K.1). -/
def Alam_ch (μ : Fin D → ℝ) (lam : Fin D → ℕ) (L : ℕ) (σ : Matrix (SlotIdx lam) (SlotIdx lam) ℂ) :
    Matrix (JMode μ → ℕ) (JMode μ → ℕ) ℂ :=
  tensToNum μ L (ptrE ((Wmat μ lam L)ᴴ * σ * Wmat μ lam L)) +
    ((PH lam - Wmat μ lam L * (Wmat μ lam L)ᴴ) * σ).trace • vacNum μ

/-- The forward channel `T_n(σ) = Σ_{λ∈Λ_n} A_λ(Tr_{K_λ}(Π_λ σ Π_λ)) + Tr((I − Π_{Λ_n})σ)|0⟩⟨0|` (K.2),
with `L = L_n`. -/
def Tn (μ : Fin D → ℝ) (α η : ℝ) (n : ℕ)
    (V : ∀ lam : Fin D → ℕ, Matrix (Fin n → Fin D) (SlotIdx lam × Fin (dimV lam)) ℂ)
    (σ : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ) : Matrix (JMode μ → ℕ) (JMode μ → ℕ) ℂ :=
  ∑ lam ∈ (Par n D).filter (· ∈ typicalSet μ α n), Alam_ch μ lam (cutL η n) (ptrK lam (V lam) σ) +
    ((1 - ∑ lam ∈ (Par n D).filter (· ∈ typicalSet μ α n), V lam * (V lam)ᴴ) * σ).trace • vacNum μ

/-- `B_λ(σ) = W_λ(P_{≤N_n} σ P_{≤N_n} ⊗ ω_λ)W_λ† + Tr((I − P_{≤N_n})σ) ω^{H_λ}_λ` (K.12), with
`σ` in the number basis and `W_λ` at `L = L_n`. -/
def Blam_ch (μ : Fin D → ℝ) (lam : Fin D → ℕ) (η : ℝ) (n : ℕ)
    (σ : Matrix (JMode μ → ℕ) (JMode μ → ℕ) ℂ) : Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  Wmat μ lam (cutL η n) * fockOpE (numToTens μ (cutL η n)
      (Matrix.of fun x y => if numTot x ≤ cutN η n ∧ numTot y ≤ cutN η n then σ x y else 0))
      (omegaE μ lam) * (Wmat μ lam (cutL η n))ᴴ +
    (∑' x, if cutN η n < numTot x then σ x x else 0) • omegaE μ lam

/-- The reverse channel `S_n(σ) = ⊕_{λ∈Λ_n} p_{λ,n}(B_λ(σ) ⊗ ω^{K_λ}) + Tr(σ) τ^atyp_n`,
`τ^atyp_n = ⊕_{λ∉Λ_n} p_{λ,n}(ρ_{λ,0} ⊗ ω^{K_λ})`, `ω^{K_λ} = I/dim K_λ` (K.13)-(K.14), embedded by `V`. -/
def Sn (μ : Fin D → ℝ) (α η : ℝ) (n : ℕ)
    (V : ∀ lam : Fin D → ℕ, Matrix (Fin n → Fin D) (SlotIdx lam × Fin (dimV lam)) ℂ)
    (σ : Matrix (JMode μ → ℕ) (JMode μ → ℕ) ℂ) : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ :=
  ∑ lam ∈ Par n D, (pLam μ lam : ℂ) • (V lam *
    Matrix.kroneckerMap (· * ·)
      (if lam ∈ typicalSet μ α n then Blam_ch μ lam η n σ
        else (∑' x, σ x x) • rhoLam0 μ lam)
      (((dimV lam : ℂ)⁻¹) • (1 : Matrix (Fin (dimV lam)) (Fin (dimV lam)) ℂ)) * (V lam)ᴴ)

end SymBreakQGT


