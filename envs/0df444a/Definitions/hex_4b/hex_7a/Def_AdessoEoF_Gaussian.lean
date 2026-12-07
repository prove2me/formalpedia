-- Prove2me | Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian
-- name    : AdessoEoF_Gaussian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:29.138407+00:00
-- url     : https://prove2.me/theorems/4b7ad8fc-7539-51e6-b3b5-2890eb31c24d
-- title:
--   Gaussian states, covariance matrices and the Gaussian entanglement of formation
-- statement:
--   Quadratures are ordered $(x_A,p_A,x_B,p_B)$, $[R_j,R_k]=i\Omega_{jk}$, $\Omega=J\oplus J$, $J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$.
--
--   1. $V$ is a **physical** covariance matrix when $V+\tfrac i2\Omega\ge0$. Its symplectic eigenvalues $\nu_k$ are the moduli of the eigenvalues $\pm i\nu_k$ of $\Omega V$; $\gamma$ is **pure** when it is physical with all $\nu_k=\tfrac12$. A Gaussian state with covariance $\gamma$ has entropy $\sum_k g(\nu_k-\tfrac12)$.
--   2. A density matrix $\rho$ is a **Gaussian state** with first moments $d$ and covariance matrix $V$ when every quadrature $\ell^{\mathsf T}R$ has the normal distribution $N(\ell^{\mathsf T}d,\ell^{\mathsf T}V\ell)$ (stated through all moments, with finite photon-number moments of every order).
--   3. The **Gaussian entanglement of formation** of a two-mode covariance matrix (Eq. (17), Ref. [15]):
--   $$
--   E_F^G(V)=\inf\Big\{g\big(\sqrt{\det\gamma_{p,A}}-\tfrac12\big):\gamma_p\ \text{pure},\ \gamma_p\le V\Big\},
--   $$
--   and for $m+n$ modes, $\inf\{\sum_kg(\nu_k(\gamma_{p,A})-\tfrac12):\gamma_p\text{ pure},\gamma_p\le V\}$.
--   4. A two-mode covariance matrix is **separable** when $V\ge\gamma_A\oplus\gamma_B$ for physical single-mode $\gamma_A,\gamma_B$ (Werner–Wolf).
--   5. $Sp(2,\mathbb R)$, local maps $S_A\oplus S_B$, the exchange of parties, $V_q$ (Eq. (S65)), $N_{t,u,v}$ (Eq. (S66), $\theta=\arctan t$), the squeezed-thermal form $\begin{pmatrix}aI&kZ\\kZ&bI\end{pmatrix}$, the displacement matrix $\langle m|D(\alpha)|n\rangle$ and local displacements $W(\xi)$ with $W(\xi)^\dagger RW(\xi)=R+\xi$, and bisymmetric covariance matrices.
--
--   **Formalization Note** The Gaussian-state predicate uses the characterization by normal quadrature distributions. $E_F^G$ is an infimum in $[0,\infty]$.
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, pp. 1-3, Eqs. (13)-(14), (17)-(18); Sec. S3, Eqs. (S64)-(S66), p. 10; Sec. S4, p. 11; Sec. S5, p. 12

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock

open scoped ENNReal ComplexConjugate ComplexOrder
open MeasureTheory ProbabilityTheory Matrix

namespace AdessoEoF

/-!
# Gaussian states, covariance matrices and the Gaussian entanglement of formation

G. Adesso, *Optimality of Gaussian Entanglement of Formation*, arXiv:2608.01909v3,
pp. 1–3 (Eqs. (2), (13), (14), (16)–(18)), Sec. S3 (pp. 10–11, Eqs. (S64)–(S66)),
Sec. S4 (p. 11, Eqs. (S71)–(S72)), Sec. S5 (p. 12, Eq. (S74)).

Conventions of the paper (p. 1–2): quadratures ordered `(x_A, p_A, x_B, p_B)`,
`[R_j, R_k] = iΩ_{jk}`, `Ω = J ⊕ J`, `J = [[0, 1], [−1, 0]]`, covariance
`V_{jk} = ⟨{R_j − d_j, R_k − d_k}⟩/2`, vacuum `V = I/2`.

* Two-mode covariance matrices are real `(Fin 2 ⊕ Fin 2)`-indexed matrices (`inl` = mode `A`,
  `inr` = mode `B`, `0` = `x`, `1` = `p`); `Ω2 = J ⊕ J`. Multimode bipartite ones are indexed by
  `(MA × Fin 2) ⊕ (MB × Fin 2)` with `OmegaBi`; single systems by `M × Fin 2` with `OmegaM`.
* `IsPhysicalCM Ω V`: `V + (i/2)Ω ≥ 0` (the uncertainty principle; it forces `V` symmetric).
* The symplectic eigenvalues `ν_k` of `V` are the moduli of the eigenvalues `±iν_k` of `ΩV`;
  `IsPureCM Ω γ`: `γ` physical with all symplectic eigenvalues `1/2` (a pure Gaussian state).
  `gaussEntropyCM Ω γ = ∑_k g(ν_k − 1/2)`, the entropy of a Gaussian state with covariance `γ`.
* `IsGaussianWith N R ρ d V`: `ρ` is a Gaussian state with first moments `d` and covariance
  matrix `V` for the quadratures `R`: a density matrix with finite moments of the number
  function `N` of every order, all of whose quadrature distributions are normal: for every real
  `ℓ` and `k`, `Tr(ρ (ℓᵀR)^k) = ∫ x^k dN(ℓᵀd, ℓᵀVℓ)`. Specializations: `IsGaussian2`
  (two-mode), `IsGaussianBi` (bipartite multimode), `IsGaussian1` (single system).
* `EFG2 V = inf { g(√det γ_{p,A} − 1/2) : γ_p pure two-mode covariance matrix, γ_p ≤ V }`
  (Eq. (17), Ref. [15]); `EFGBi V = inf { ∑_k g(ν_k(γ_{p,A}) − 1/2) : γ_p pure, γ_p ≤ V }`
  (multimode, Eq. (18)).
* `IsSepCM2 V`: the two-mode Gaussian state with covariance `V` is separable, i.e.
  `V ≥ γ_A ⊕ γ_B` for physical single-mode covariance matrices `γ_A`, `γ_B`
  (Werner–Wolf criterion).
* `IsSp2 S`: `S J Sᵀ = J` (`S ∈ Sp(2, ℝ)`); `localSymp S_A S_B = S_A ⊕ S_B`; `swapCM V` exchanges
  the parties.
* `Vq q` (Eq. (S65)) and `Nnoise t u v` (Eq. (S66), `θ = arctan t`).
* `dispEntry α m n = ⟨m|D(α)|n⟩`, the Fock matrix of the displacement `D(α) = exp(αa† − ᾱa)`;
  `dispVec ξ ψ = W(ξ)ψ` for the local two-mode displacement with `W(ξ)† R W(ξ) = R + ξ`
  (`α_A = (ξ_{x_A} + iξ_{p_A})/√2`, `α_B = (ξ_{x_B} + iξ_{p_B})/√2`).
* `IsBisymmetricCM V`: invariant under all permutations of Alice's modes and of Bob's modes.

**Formalization Note.** A state is Gaussian iff every quadrature `ℓᵀR` has a normal outcome
distribution (the characteristic function `χ(ξ) = Tr(ρ e^{i ξᵀΩR})` restricted to each ray is
the characteristic function of that distribution); a normal law is determined by its moments,
and the finite-moment clause makes the Fock-basis moment sums absolutely convergent. `ℓᵀVℓ ≥ 0`
for every physical `V`. The quadratic forms `ℓᵀVℓ` determine only the symmetric part of `V`, so the
symmetry `Vᵀ = V` of a covariance matrix is stated explicitly (without it a non-symmetric `V` with
the right symmetric part would be admitted, and `E_F^G(V)` would be `∞`). `EFG2`, `EFGBi` are infima in `[0, ∞]` (empty set ↦ `∞`; for a physical
`V` the set is nonempty).
-/

/-- `J = [[0, 1], [−1, 0]]`. -/
def J2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- The two-mode symplectic form `Ω = J ⊕ J`. -/
def Ω2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks J2 0 0 J2

/-- The symplectic form of the modes `M`, `⊕_{j ∈ M} J`. -/
def OmegaM (M : Type*) [DecidableEq M] : Matrix (M × Fin 2) (M × Fin 2) ℝ :=
  fun a b => if a.1 = b.1 then J2 a.2 b.2 else 0

/-- The symplectic form of a bipartite system, `Ω_A ⊕ Ω_B`. -/
def OmegaBi (MA MB : Type*) [DecidableEq MA] [DecidableEq MB] :
    Matrix ((MA × Fin 2) ⊕ (MB × Fin 2)) ((MA × Fin 2) ⊕ (MB × Fin 2)) ℝ :=
  fromBlocks (OmegaM MA) 0 0 (OmegaM MB)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `V` is a physical covariance matrix: `V + (i/2)Ω ≥ 0`. -/
def IsPhysicalCM (Ω V : Matrix n n ℝ) : Prop :=
  (V.map (fun x => (x : ℂ)) + (Complex.I / 2) • Ω.map (fun x => (x : ℂ))).PosSemidef

/-- The eigenvalues (with multiplicity) of `ΩV`, which are `±iν_k` for the symplectic
eigenvalues `ν_k` of `V`. -/
noncomputable def sympRoots (Ω V : Matrix n n ℝ) : Multiset ℂ :=
  ((Ω * V).map (fun x => (x : ℂ))).charpoly.roots

/-- `γ` is the covariance matrix of a pure Gaussian state: physical, with all symplectic
eigenvalues equal to `1/2`. -/
def IsPureCM (Ω γ : Matrix n n ℝ) : Prop :=
  IsPhysicalCM Ω γ ∧ ∀ μ ∈ sympRoots Ω γ, ‖μ‖ = 1 / 2

/-- `∑_k g(ν_k − 1/2)` over the symplectic eigenvalues of `γ` (each `ν_k` appears as `±iν_k`,
hence the factor `1/2`): the entropy of the Gaussian state with covariance `γ`. -/
noncomputable def gaussEntropyCM (Ω γ : Matrix n n ℝ) : ℝ :=
  ((sympRoots Ω γ).map (fun μ => gFun (‖μ‖ - 1 / 2))).sum / 2

/-- The linear combination `ℓᵀR` of a family of quadratures. -/
noncomputable def linComb {ι κ : Type*} [Fintype κ] (ℓ : κ → ℝ) (R : κ → CoeffOp ι) :
    CoeffOp ι :=
  fun f x => ∑ r, (ℓ r : ℂ) * R r f x

/-- `ρ` is a Gaussian state with first moments `d` and covariance matrix `V` with respect to the
quadratures `R`: `V` is symmetric (as every covariance matrix `V_{jk} = ⟨{R_j − d_j, R_k − d_k}⟩/2`
is), and `ρ` is a density matrix with finite moments of `N` of all orders whose every quadrature
`ℓᵀR` has the normal distribution `N(ℓᵀd, ℓᵀVℓ)` (all moments agree). -/
def IsGaussianWith {ι κ : Type*} [Fintype κ] (N : ι → ℕ) (R : κ → CoeffOp ι)
    (ρ : ι → ι → ℂ) (d : κ → ℝ) (V : Matrix κ κ ℝ) : Prop :=
  Vᵀ = V ∧ IsDensity ρ ∧
    (∀ k : ℕ, ∑' x, ENNReal.ofReal ((N x : ℝ) ^ k * (ρ x x).re) < ⊤) ∧
    ∀ (ℓ : κ → ℝ) (k : ℕ),
      traceOp ((linComb ℓ R)^[k]) ρ =
        ((∫ x, x ^ k ∂(gaussianReal (ℓ ⬝ᵥ d) (ℓ ⬝ᵥ (V *ᵥ ℓ)).toNNReal) : ℝ) : ℂ)

/-- A two-mode Gaussian state with first moments `d` and covariance matrix `V`
(quadratures `(x_A, p_A, x_B, p_B)`). -/
def IsGaussian2 (ρ : TwoModeIdx → TwoModeIdx → ℂ) (d : Fin 2 ⊕ Fin 2 → ℝ)
    (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : Prop :=
  IsGaussianWith totalN (Rpair () ()) ρ d V

/-- A Gaussian state of a bipartite multimode system. -/
def IsGaussianBi {MA MB : Type*} [Fintype MA] [Fintype MB] [DecidableEq MA] [DecidableEq MB]
    (ρ : BiIdx MA MB → BiIdx MA MB → ℂ) (d : (MA × Fin 2) ⊕ (MB × Fin 2) → ℝ)
    (V : Matrix ((MA × Fin 2) ⊕ (MB × Fin 2)) ((MA × Fin 2) ⊕ (MB × Fin 2)) ℝ) : Prop :=
  IsGaussianWith totalN RM ρ d V

/-- A Gaussian state of a single (unpartitioned) system of modes `M`. -/
def IsGaussian1 {M : Type*} [Fintype M] [DecidableEq M] (ρ : Occ M → Occ M → ℂ)
    (d : M × Fin 2 → ℝ) (V : Matrix (M × Fin 2) (M × Fin 2) ℝ) : Prop :=
  IsGaussianWith (fun x => ∑ j, x j) R1 ρ d V

/-- The Gaussian entanglement of formation of a two-mode covariance matrix (Eq. (17), Ref. [15]):
`inf { g(√det γ_{p,A} − 1/2) : γ_p pure, γ_p ≤ V }`, in `[0, ∞]`. -/
noncomputable def EFG2 (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (_ : IsPureCM Ω2 γ ∧ (V - γ).PosSemidef),
    ENNReal.ofReal (gFun (Real.sqrt γ.toBlocks₁₁.det - 1 / 2))

/-- The Gaussian entanglement of formation of a bipartite multimode covariance matrix
(Eq. (18)): `inf { ∑_k g(ν_k(γ_{p,A}) − 1/2) : γ_p pure, γ_p ≤ V }`, in `[0, ∞]`. -/
noncomputable def EFGBi {MA MB : Type*} [Fintype MA] [Fintype MB] [DecidableEq MA]
    [DecidableEq MB]
    (V : Matrix ((MA × Fin 2) ⊕ (MB × Fin 2)) ((MA × Fin 2) ⊕ (MB × Fin 2)) ℝ) : ℝ≥0∞ :=
  ⨅ (γ : Matrix ((MA × Fin 2) ⊕ (MB × Fin 2)) ((MA × Fin 2) ⊕ (MB × Fin 2)) ℝ)
    (_ : IsPureCM (OmegaBi MA MB) γ ∧ (V - γ).PosSemidef),
    ENNReal.ofReal (gaussEntropyCM (OmegaM MA) γ.toBlocks₁₁)

/-- The two-mode Gaussian state with covariance `V` is separable: `V ≥ γ_A ⊕ γ_B` for physical
single-mode covariance matrices (Werner–Wolf criterion). -/
def IsSepCM2 (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : Prop :=
  ∃ γA γB : Matrix (Fin 2) (Fin 2) ℝ, IsPhysicalCM J2 γA ∧ IsPhysicalCM J2 γB ∧
    (V - fromBlocks γA 0 0 γB).PosSemidef

/-- `S ∈ Sp(2, ℝ)`: `S J Sᵀ = J`. -/
def IsSp2 (S : Matrix (Fin 2) (Fin 2) ℝ) : Prop := S * J2 * Sᵀ = J2

/-- The local symplectic map `S_A ⊕ S_B`. -/
def localSymp (SA SB : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks SA 0 0 SB

/-- The covariance matrix with the two parties exchanged. -/
def swapCM (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  V.submatrix Sum.swap Sum.swap

/-- The covariance matrix of the TMSV `Ψ_q` (Eq. (S65)). -/
noncomputable def Vq (q : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  (1 / (2 * (1 - q ^ 2))) •
    fromBlocks !![1 + q ^ 2, 0; 0, 1 + q ^ 2] !![2 * q, 0; 0, -2 * q]
      !![2 * q, 0; 0, -2 * q] !![1 + q ^ 2, 0; 0, 1 + q ^ 2]

/-- The noise matrix `N_{t,u,v}` (Eq. (S66)), with `θ = arctan t`, `c = cos θ`, `s = sin θ`. -/
noncomputable def Nnoise (t u v : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  let c := Real.cos (Real.arctan t)
  let s := Real.sin (Real.arctan t)
  (1 / 2 : ℝ) •
    fromBlocks !![u * c ^ 2, 0; 0, v * c ^ 2] !![u * c * s, 0; 0, -(v * c * s)]
      !![u * c * s, 0; 0, -(v * c * s)] !![u * s ^ 2, 0; 0, v * s ^ 2]

/-- The squeezed-thermal standard form with marginal blocks `aI₂`, `bI₂` and correlation block
`k diag(1, −1)` (Sec. S5). -/
def stCM (a b k : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks !![a, 0; 0, a] !![k, 0; 0, -k] !![k, 0; 0, -k] !![b, 0; 0, b]

/-- The generalized Laguerre polynomial `L_n^{(k)}(x) = ∑_{i=0}^n (−1)^i C(n+k, n−i) x^i / i!`. -/
noncomputable def genLaguerre (n k : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * ((n + k).choose (n - i) : ℝ) * x ^ i / (i.factorial : ℝ)

/-- `⟨m|D(α)|n⟩` for the displacement operator `D(α) = exp(αa† − ᾱa)` (Cahill–Glauber):
`e^{−|α|²/2} √(n!/m!) α^{m−n} L_n^{(m−n)}(|α|²)` for `m ≥ n`, and
`e^{−|α|²/2} √(m!/n!) (−ᾱ)^{n−m} L_m^{(n−m)}(|α|²)` for `m < n`. -/
noncomputable def dispEntry (α : ℂ) (m n : ℕ) : ℂ :=
  (Real.exp (-(‖α‖ ^ 2) / 2) : ℂ) *
    if n ≤ m then
      (Real.sqrt ((n.factorial : ℝ) / m.factorial) : ℂ) * α ^ (m - n) *
        (genLaguerre n (m - n) (‖α‖ ^ 2) : ℂ)
    else
      (Real.sqrt ((m.factorial : ℝ) / n.factorial) : ℂ) * (-(conj α)) ^ (n - m) *
        (genLaguerre m (n - m) (‖α‖ ^ 2) : ℂ)

/-- The local displacement `W(ξ) = D(α_A) ⊗ D(α_B)` of the two-mode system by the phase-space
vector `ξ = (ξ_{x_A}, ξ_{p_A}, ξ_{x_B}, ξ_{p_B})`, applied to a vector `ψ`
(`α = (ξ_x + iξ_p)/√2`, so that `W(ξ)† R W(ξ) = R + ξ`). -/
noncomputable def dispVec (ξ : Fin 2 ⊕ Fin 2 → ℝ) (ψ : TwoModeIdx → ℂ) : TwoModeIdx → ℂ :=
  let αA : ℂ := ((ξ (Sum.inl 0) : ℂ) + Complex.I * ξ (Sum.inl 1)) / (Real.sqrt 2 : ℂ)
  let αB : ℂ := ((ξ (Sum.inr 0) : ℂ) + Complex.I * ξ (Sum.inr 1)) / (Real.sqrt 2 : ℂ)
  fun x => ∑' y : TwoModeIdx,
    dispEntry αA (x.1 ()) (y.1 ()) * dispEntry αB (x.2 ()) (y.2 ()) * ψ y

/-- A bisymmetric covariance matrix of `m + n` modes: invariant under every permutation of
Alice's modes and every permutation of Bob's modes. -/
def IsBisymmetricCM {m n : ℕ}
    (V : Matrix ((Fin m × Fin 2) ⊕ (Fin n × Fin 2)) ((Fin m × Fin 2) ⊕ (Fin n × Fin 2)) ℝ) :
    Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
    let P : (Fin m × Fin 2) ⊕ (Fin n × Fin 2) → (Fin m × Fin 2) ⊕ (Fin n × Fin 2) :=
      Sum.map (fun a => (σ a.1, a.2)) (fun b => (τ b.1, b.2))
    V.submatrix P P = V

end AdessoEoF


