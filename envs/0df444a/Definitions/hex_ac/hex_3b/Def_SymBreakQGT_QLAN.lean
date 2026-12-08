-- Prove2me | Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN
-- name    : SymBreakQGT_QLAN
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:08:07.411742+00:00
-- url     : https://prove2.me/theorems/ac3bfa48-6dfb-5cb7-a269-87a68e1eeee1
-- title:
--   Unitary-orbit model ρ_{Z,n}, generator K(Z), limit model Φ_Z, K.8 data C, pinching, and the Schur–Weyl weights p_{λ,n}, Λ_n, ε^{atyp}_n, block gaps, δ_*
-- statement:
--   # Unitary-orbit model and its Gaussian limit (QLAN), and the Schur–Weyl weights
--
--   Yamaguchi–Tajima, arXiv:2609.11926v3, Appendix I (SM pp. 43-53, PDF 53-63), Eqs. (I.1)-(I.5),
--   (I.21)-(I.34), (I.38)-(I.50), (I.60)-(I.62), Definitions I.2, I.4, I.9, I.12, and Theorem K.8 /
--   C.3 (Eqs. (K.44)-(K.50), (C.8)-(C.14)).
--
--   The reference state `ρ₀ = Σ_k μ_k |e_k⟩⟨e_k|` is given with a fixed eigen-decomposition `(μ, e)`
--   (I.32). With `J = {(k, l) : μ_k > μ_l}`:
--
--   * `JMode μ` — the labels `(k, l) ∈ J`; the horizontal one-particle space `K_hor = ⊕_{ζ_a>ζ_b} K_ab`
--     has orthonormal basis `E_kl`, `(k, l) ∈ J` (I.33), so `Z ∈ K_hor` is its coordinate vector
--     `z : J → ℂ` and `‖Z‖² = Σ |z_kl|²`; `F_hor = Γ_s(K_hor)` is the `|J|`-mode Fock space.
--   * `Kgen μ e z = Σ_{(k,l) ∈ J} (z_kl |e_l⟩⟨e_k| − z̄_kl |e_k⟩⟨e_l|)/√(μ_k − μ_l)` — the generator
--     `K(Z)` (I.28), (I.34).
--   * `unitaryN n K = exp(n^{−1/2} K)` and `rhoZn ρ₀ μ e z n = (U_n(Z) ρ₀ U_n(Z)†)^{⊗n}` (I.29).
--   * `rhoZnRate ρ₀ μ e r z n = (U_{m_n}(√r_n Z) ρ₀ U_{m_n}(√r_n Z)†)^{⊗m_n}`, `m_n = ⌊rn⌋`,
--     `r_n = m_n/n` (I.50).
--   * `Phi0 μ = ⊗_{(k,l) ∈ J} φ_{β_kl}`, `e^{−β_kl} = μ_l/μ_k` (vacuum if `μ_l = 0`) (I.42), (K.48);
--     `PhiZ μ z = D(Z) Φ₀ D(Z)†` (Definition I.4), (K.47).
--   * `qlanC μ e X` — `C_{(k,l),i} = i √(μ_k − μ_l) ⟨l|X_i|k⟩` (K.50); `localModel ρ X u n m` —
--     `(e^{i n^{−1/2} Σ u_i X_i} ρ e^{−i n^{−1/2} Σ u_i X_i})^{⊗m}` (C.4), (C.5), (K.44); `eNorm u` —
--     the Euclidean norm of `u ∈ ℝ^p`.
--   * `pinch μ e X = Σ_{μ_k = μ_l} ⟨e_k|X|e_l⟩ |e_k⟩⟨e_l|` — the spectral pinching `𝒟` (I.5).
--   * Partitions `λ ⊢ n` with at most `D` rows, the Schur function `s_λ` and `dim K_λ` (number of standard
--     tableaux) are the published `OneHalfDeFinetti.Par n D`, `OneHalfDeFinetti.schur D λ` and
--     `OneHalfDeFinetti.dimV λ`; `pLam μ λ = dim K_λ · s_λ(μ)` (I.62) (`Tr π_λ(ρ₀) = s_λ(μ)`, the Weyl
--     character formula).
--   * `typicalSet μ α n` — `Λ_n` (Definition I.9); `epsAtyp μ α n = Σ_{λ ∉ Λ_n} p_{λ,n}` (I.80);
--     `blockGap μ lam k l = λ̄_a − λ̄_b` (Definition I.12) for `k ∈ I_a`, `l ∈ I_b`;
--     `deltaStar μ = min_{μ_k > μ_l} (μ_k − μ_l)` (I.21).
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Appendix I, SM pp. 43-53; Theorem K.8, SM p. 101

import Mathlib
import Definitions.hex_5c.hex_33.Def_SymBreakQGT_Gaussian
import Definitions.hex_85.hex_7a.Def_OneHalfDeFinetti_Young

/-!
# Unitary-orbit model and its Gaussian limit (QLAN), and the Schur–Weyl weights

Yamaguchi–Tajima, arXiv:2609.11926v3, Appendix I (SM pp. 43-53, PDF 53-63), Eqs. (I.1)-(I.5),
(I.21)-(I.34), (I.38)-(I.50), (I.60)-(I.62), Definitions I.2, I.4, I.9, I.12, and Theorem K.8 /
C.3 (Eqs. (K.44)-(K.50), (C.8)-(C.14)).

The reference state `ρ₀ = Σ_k μ_k |e_k⟩⟨e_k|` is given with a fixed eigen-decomposition `(μ, e)`
(I.32). With `J = {(k, l) : μ_k > μ_l}`:

* `JMode μ` — the labels `(k, l) ∈ J`; the horizontal one-particle space `K_hor = ⊕_{ζ_a>ζ_b} K_ab`
  has orthonormal basis `E_kl`, `(k, l) ∈ J` (I.33), so `Z ∈ K_hor` is its coordinate vector
  `z : J → ℂ` and `‖Z‖² = Σ |z_kl|²`; `F_hor = Γ_s(K_hor)` is the `|J|`-mode Fock space.
* `Kgen μ e z = Σ_{(k,l) ∈ J} (z_kl |e_l⟩⟨e_k| − z̄_kl |e_k⟩⟨e_l|)/√(μ_k − μ_l)` — the generator
  `K(Z)` (I.28), (I.34).
* `unitaryN n K = exp(n^{−1/2} K)` and `rhoZn ρ₀ μ e z n = (U_n(Z) ρ₀ U_n(Z)†)^{⊗n}` (I.29).
* `rhoZnRate ρ₀ μ e r z n = (U_{m_n}(√r_n Z) ρ₀ U_{m_n}(√r_n Z)†)^{⊗m_n}`, `m_n = ⌊rn⌋`,
  `r_n = m_n/n` (I.50).
* `Phi0 μ = ⊗_{(k,l) ∈ J} φ_{β_kl}`, `e^{−β_kl} = μ_l/μ_k` (vacuum if `μ_l = 0`) (I.42), (K.48);
  `PhiZ μ z = D(Z) Φ₀ D(Z)†` (Definition I.4), (K.47).
* `qlanC μ e X` — `C_{(k,l),i} = i √(μ_k − μ_l) ⟨l|X_i|k⟩` (K.50); `localModel ρ X u n m` —
  `(e^{i n^{−1/2} Σ u_i X_i} ρ e^{−i n^{−1/2} Σ u_i X_i})^{⊗m}` (C.4), (C.5), (K.44); `eNorm u` —
  the Euclidean norm of `u ∈ ℝ^p`.
* `pinch μ e X = Σ_{μ_k = μ_l} ⟨e_k|X|e_l⟩ |e_k⟩⟨e_l|` — the spectral pinching `𝒟` (I.5).
* Partitions `λ ⊢ n` with at most `D` rows, the Schur function `s_λ` and `dim K_λ` (number of standard
  tableaux) are the published `OneHalfDeFinetti.Par n D`, `OneHalfDeFinetti.schur D λ` and
  `OneHalfDeFinetti.dimV λ`; `pLam μ λ = dim K_λ · s_λ(μ)` (I.62) (`Tr π_λ(ρ₀) = s_λ(μ)`, the Weyl
  character formula).
* `typicalSet μ α n` — `Λ_n` (Definition I.9); `epsAtyp μ α n = Σ_{λ ∉ Λ_n} p_{λ,n}` (I.80);
  `blockGap μ lam k l = λ̄_a − λ̄_b` (Definition I.12) for `k ∈ I_a`, `l ∈ I_b`;
  `deltaStar μ = min_{μ_k > μ_l} (μ_k − μ_l)` (I.21).
-/

noncomputable section

open Matrix
open scoped ComplexOrder ENNReal

attribute [local instance] Classical.propDecidable

namespace SymBreakQGT

section Orbit

variable {d : Type} [Fintype d] [DecidableEq d]

/-- The labels `(k, l)` with `μ_k > μ_l` (I.33), (K.45): the modes of `F_hor`. -/
def JMode (μ : d → ℝ) : Type := {kl : d × d // μ kl.2 < μ kl.1}

instance (μ : d → ℝ) : Fintype (JMode μ) := by unfold JMode; infer_instance
instance (μ : d → ℝ) : DecidableEq (JMode μ) := by unfold JMode; infer_instance

/-- The norm `‖Z‖ = (Σ |z_kl|²)^{1/2}` of `Z = Σ z_kl E_kl ∈ K_hor`. -/
def khorNorm {μ : d → ℝ} (z : JMode μ → ℂ) : ℝ := Real.sqrt (∑ j, ‖z j‖ ^ 2)

/-- The generator `K(Z) = Σ_{(k,l) ∈ J} (z_kl |e_l⟩⟨e_k| − z̄_kl |e_k⟩⟨e_l|)/√(μ_k − μ_l)` (I.34). -/
def Kgen (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (z : JMode μ → ℂ) :
    Matrix d d ℂ :=
  ∑ j : JMode μ, ((Real.sqrt (μ j.1.1 - μ j.1.2) : ℂ)⁻¹) •
    (z j • ketbra (e j.1.2).ofLp (e j.1.1).ofLp - star (z j) • ketbra (e j.1.1).ofLp (e j.1.2).ofLp)

/-- `U_n(Z) = exp(n^{−1/2} K)` (I.29). -/
def unitaryN (n : ℕ) (K : Matrix d d ℂ) : Matrix d d ℂ :=
  NormedSpace.exp (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℂ) • K)

/-- `V ρ V†`. -/
def conjBy (V ρ : Matrix d d ℂ) : Matrix d d ℂ := V * ρ * Vᴴ

/-- The finite model `ρ_{Z,n} = (U_n(Z) ρ₀ U_n(Z)†)^{⊗n}` (I.29). -/
def rhoZn (ρ₀ : Matrix d d ℂ) (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d))
    (z : JMode μ → ℂ) (n : ℕ) : Matrix (Fin n → d) (Fin n → d) ℂ :=
  ShadowTomography.UpperBound.tensorPow (conjBy (unitaryN n (Kgen μ e z)) ρ₀) n

/-- The rate-scaled model `ρ^{(r)}_{Z,n} = (U_{m_n}(√r_n Z) ρ₀ U_{m_n}(√r_n Z)†)^{⊗m_n}` with
`m_n = ⌊rn⌋`, `r_n = m_n/n` (I.50). -/
def rhoZnRate (ρ₀ : Matrix d d ℂ) (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d))
    (r : ℝ) (z : JMode μ → ℂ) (n : ℕ) : Matrix (Fin ⌊r * n⌋₊ → d) (Fin ⌊r * n⌋₊ → d) ℂ :=
  ShadowTomography.UpperBound.tensorPow (conjBy (unitaryN ⌊r * n⌋₊
    (Kgen μ e ((Real.sqrt ((⌊r * n⌋₊ : ℝ) / n) : ℂ) • z))) ρ₀) ⌊r * n⌋₊

/-- The reference Gaussian state `Φ₀ = ⊗_{(k,l) ∈ J} φ_{β_kl}`, `e^{−β_kl} = μ_l/μ_k`, the vacuum on
kernel pairs `μ_l = 0` (I.42), (K.48). -/
def Phi0 (μ : d → ℝ) : Matrix (JMode μ → ℕ) (JMode μ → ℕ) ℂ :=
  thermalFock fun j : JMode μ => μ j.1.2 / μ j.1.1

/-- The limit model `Φ_Z = D(Z) Φ₀ D(Z)†` (Definition I.4). -/
def PhiZ (μ : d → ℝ) (z : JMode μ → ℂ) : Matrix (JMode μ → ℕ) (JMode μ → ℕ) ℂ :=
  dispState z (Phi0 μ)

/-- `C_{(k,l),i} = i √(μ_k − μ_l) ⟨e_l|X_i|e_k⟩` (K.50), (C.14). -/
def qlanC {ι : Type*} (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d))
    (X : ι → Matrix d d ℂ) : Matrix (JMode μ) ι ℂ :=
  Matrix.of fun j i => Complex.I * (Real.sqrt (μ j.1.1 - μ j.1.2) : ℂ) *
    braket (e j.1.2).ofLp (X i) (e j.1.1).ofLp

/-- The local unitary model with `m` copies,
`(e^{i n^{−1/2} Σ u_i X_i} ρ e^{−i n^{−1/2} Σ u_i X_i})^{⊗m}`: `ρ_{u,n}` for `m = n` (C.4) and
`ρ^{(r)}_{u,n}` for `m = ⌊rn⌋` (C.5), (K.44). -/
def localModel {ι : Type*} [Fintype ι] (ρ : Matrix d d ℂ) (X : ι → Matrix d d ℂ) (u : ι → ℝ)
    (n m : ℕ) : Matrix (Fin m → d) (Fin m → d) ℂ :=
  ShadowTomography.UpperBound.tensorPow (conjBy (NormedSpace.exp ((Complex.I * ((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℂ)) •
    ∑ i, (u i : ℂ) • X i)) ρ) m

/-- The Euclidean norm `‖u‖ = (Σ u_i²)^{1/2}` of a parameter `u ∈ ℝ^p`. -/
def eNorm {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ := Real.sqrt (∑ i, u i ^ 2)

/-- The spectral pinching `𝒟(X) = Σ_a P_a X P_a` (I.5) in the eigenbasis `e`. -/
def pinch (μ : d → ℝ) (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (X : Matrix d d ℂ) :
    Matrix d d ℂ :=
  ∑ k, ∑ l, if μ k = μ l then braket (e k).ofLp X (e l).ofLp • ketbra (e k).ofLp (e l).ofLp else 0

end Orbit

section SchurWeyl

variable {D : ℕ}

open OneHalfDeFinetti

/-- `p_{λ,n} = dim K_λ · Tr π_λ(ρ₀) = dim K_λ · s_λ(μ)` (I.62), with the published
`OneHalfDeFinetti.dimV` (number of standard tableaux) and `OneHalfDeFinetti.schur` (Schur function). -/
def pLam (μ : Fin D → ℝ) (lam : Fin D → ℕ) : ℝ := dimV lam * schur D lam μ

/-- `R = rank ρ₀`, the number of positive eigenvalues. -/
def rankOf (μ : Fin D → ℝ) : ℕ := (Finset.univ.filter fun i => 0 < μ i).card

/-- `λ_{R+1} = 0`: every row of index `≥ R` (0-based) is empty. -/
def RowsBeyondRankVanish (μ : Fin D → ℝ) (lam : Fin D → ℕ) : Prop :=
  ∀ i : Fin D, rankOf μ ≤ (i : ℕ) → lam i = 0

/-- The typical set `Λ_n = {λ ⊢ n : λ_{R+1} = 0, |λ_i − nμ_i| ≤ n^α (i ≤ R)}` (Definition I.9). -/
def typicalSet (μ : Fin D → ℝ) (α : ℝ) (n : ℕ) : Set (Fin D → ℕ) :=
  {lam | lam ∈ Par n D ∧ RowsBeyondRankVanish μ lam ∧
    ∀ i : Fin D, (i : ℕ) < rankOf μ → |(lam i : ℝ) - n * μ i| ≤ (n : ℝ) ^ α}

/-- `ε^{atyp}_n = Σ_{λ ⊢ n, λ ∉ Λ_n} p_{λ,n}` (I.80). -/
def epsAtyp (μ : Fin D → ℝ) (α : ℝ) (n : ℕ) : ℝ :=
  ∑ lam ∈ (Par n D).filter (fun lam => lam ∉ typicalSet μ α n), pLam μ lam

/-- The block average `λ̄_a = (1/d_a) Σ_{i ∈ I_a} λ_i` of the block `I_a = {i : μ_i = μ_k}` of `k`,
and `λ̄_0 = 0` for the kernel block (I.86). -/
def blockAvg (μ : Fin D → ℝ) (lam : Fin D → ℕ) (k : Fin D) : ℝ :=
  if 0 < μ k then
    (∑ i ∈ Finset.univ.filter (fun i => μ i = μ k), (lam i : ℝ)) /
      ((Finset.univ.filter (fun i => μ i = μ k)).card : ℝ)
  else 0

/-- The block gap `s_ab(λ) = λ̄_a − λ̄_b` for `k ∈ I_a`, `l ∈ I_b`, `ζ_a > ζ_b` (I.87). -/
def blockGap (μ : Fin D → ℝ) (lam : Fin D → ℕ) (k l : Fin D) : ℝ :=
  blockAvg μ lam k - blockAvg μ lam l

/-- The minimum spectral gap `δ_* = min_{μ_k > μ_l} (μ_k − μ_l)` (I.21) (`0` if there is no such pair). -/
def deltaStar {ι : Type*} [Fintype ι] (μ : ι → ℝ) : ℝ :=
  if h : ((Finset.univ : Finset (ι × ι)).filter fun kl => μ kl.2 < μ kl.1).Nonempty then
    ((Finset.univ : Finset (ι × ι)).filter fun kl => μ kl.2 < μ kl.1).inf' h
      (fun kl => μ kl.1 - μ kl.2)
  else 0

end SchurWeyl

end SymBreakQGT


