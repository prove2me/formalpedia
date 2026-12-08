-- Prove2me | Definitions.hex_78.hex_8b.Def_SuperaddPerm_Construction
-- name    : SuperaddPerm_Construction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:32:28.428198+00:00
-- url     : https://prove2.me/theorems/788b42b6-b1b6-5f78-a971-f09823fd90c2
-- title:
--   Permutation channel $\Phi^\sigma_N$ (Section 3.1): phase families, $P^\sigma_N$, $\Gamma^\sigma_N$, minimum output entropies, $\mathrm{err}_N$
-- statement:
--   The construction of Section 3.1. Fix $k,m\ge2$, $q\in\{1,\dots,m-1\}$, $t=q/m$, $\Theta=\mathbb Z_k^2\times\mathbb Z_m^2$.
--
--   - **Weyl–Bell basis**: $W^{(n)}_{a,b}=X_n^aZ_n^b$ ($X_ne_j=e_{j+1}$, $Z_ne_j=\zeta_n^je_j$, $\zeta_n=e^{2\pi i/n}$) and $|\alpha\rangle_n=\mathrm{vec}_n(W^{(n)}_\alpha)=n^{-1/2}\sum_j\zeta_n^{bj}|j+a\rangle\otimes|j\rangle$; $|\xi\rangle=|\alpha\rangle_k\otimes|\beta\rangle_m$ (Eqs. (10), (70)-(75)).
--   - **Phase families**: $(R_\xi)_{\xi\in\Theta}\subseteq U(\ell)$ satisfying the **rectangle trace identity** $\operatorname{tr}_\ell(R_{\alpha_1,\beta_0}R^*_{\alpha_1,\beta_1}R_{\alpha_0,\beta_1}R^*_{\alpha_0,\beta_0})=1_{\{\alpha_0=\alpha_1\text{ or }\beta_0=\beta_1\}}$ (Eq. (115); the Section 4 standing assumption). The **clock family** $R_{\alpha,\beta}=Z_\ell^{\kappa(\alpha)\mu(\beta)}$, $\kappa(a,b)=a+kb$, $\mu(c,d)=c+md$, $\ell=(k^2-1)(m^2-1)+1$ (Eqs. (86)-(88)).
--   - For a tuple $\sigma=(\sigma_\xi)_{\xi\in\Theta}$ of permutations of $[N]$: $K_N=|+\rangle_N^\perp$, $S_{\xi,N}=P_{\sigma_\xi}|_{K_N}$ ($P_\sigma e_j=e_{\sigma j}$), $H^{\rm fin}_N=(\mathbb C^k\otimes\mathbb C^k)\otimes(\mathbb C^m\otimes\mathbb C^m)\otimes K_N\otimes\mathbb C^\ell\cong\mathbb C^k\otimes E_N$, $D^\sigma_N=\sum_\xi|\xi\rangle\langle\xi|\otimes S_{\xi,N}\otimes R_\xi$, $Q_N=I_{k^2}\otimes(p_q\otimes I_m)\otimes I\otimes I_\ell$, $P^\sigma_N=D^\sigma_NQ_N(D^\sigma_N)^*$ (rank $r_N=k^2qm(N-1)\ell$), $\pi_{k,N}(A)=(A\otimes I_k)\otimes I$, $\Gamma^\sigma_N(A)=P^\sigma_N\pi_{k,N}(A)P^\sigma_N$ on the corner $M^\sigma_N=P^\sigma_NB(H^{\rm fin}_N)P^\sigma_N$, and its Schrödinger channel $\Phi^\sigma_N$, $\operatorname{Tr}(A\Phi^\sigma_N(\omega))=\omega(\Gamma^\sigma_N(A))$ (Eqs. (89)-(99)); $\bar\Phi^\sigma_N$ is the conjugate channel.
--   - $H_{\min}(\Phi^\sigma_N)$, $H_{\min}(\Phi^\sigma_N\otimes\bar\Phi^\sigma_N)$, the output body $O^\sigma_N$, $\lambda_{\max}$ in the corner, the normalized traces $\varphi_N$ (on $B(H^{\rm fin}_N)$) and $\tau^\sigma_N=\operatorname{Tr}/r_N$ (on the corner), the projection onto $E_N$, the **one-sided error** $\mathrm{err}_N(\sigma)=\sup_{A=A^*,\|A\|\le1}(\lambda_{\max}(\Gamma^\sigma_N(A))-h_{K_{k,t}}(A))$ (Eq. (134)) and the two-sided error $\sup_{A=A^*,\|A\|\le1}|\lambda_{\max}(\Gamma^\sigma_N(A))-h_{K_{k,t}}(A)|$ (Eqs. (163), (170)).
--
--   **Formalization Note** $K_N$ is encoded inside $\mathbb C^N$: every operator acts on the coordinate space $\mathbb C^k\otimes(\mathbb C^k\otimes\mathbb C^m\otimes\mathbb C^m\otimes\mathbb C^N\otimes\mathbb C^\ell)$, $D$ uses the full permutation matrices and $Q$ contains the factor $\Pi_K=I-|+\rangle\langle+|$. Since $P_\sigma$ commutes with $\Pi_K$, $P=DQD^*$ equals $P^\sigma_N$ on $H^{\rm fin}_N$ and $0$ off it. The states of the corner are the density matrices $\rho$ with $P\rho P=\rho$, and the channel sends them to $\operatorname{Tr}_E\rho$; the conjugate pair acts on the densities supported in $\operatorname{Ran}(P\otimes\bar P)$ by the partial trace over $E\otimes E$ (the isometry $J_N\otimes\bar J_N$ identifies these with $D(\mathbb C^{r_N}\otimes\mathbb C^{r_N})$). $\lambda_{\max}$ of a corner element is $\max$ over corner states of $\operatorname{Tr}(\rho X)$ (Eq. (36)), i.e. it is computed on $\operatorname{Ran}P$, not on the whole space. $\varphi_N(X)=\operatorname{Tr}X/(k^2m^2(N-1)\ell)$ is applied to operators $XP$, which vanish off $H^{\rm fin}_N$. $\mathbb Z_k$ is `Fin k` with addition mod $k$.
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Section 1.1, Eqs. (10)-(14), p. 5; Section 2.3, Eqs. (70)-(75), p. 15; Section 3.1, Eqs. (84)-(100), pp. 16-17; Eq. (134), p. 21

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics

/-!
# The finite permutation channel `Φ^σ_N` (Section 3.1)

B. Lovitz and P. Wu, arXiv:2608.25961v2, Section 1.1 (pp. 4-5, (10)-(14)), Section 2.3
(p. 15, (70)-(75)) and Section 3.1 (pp. 16-17, (84)-(100)); the one-sided error (p. 21, (134)).

**Encoding of `K_N = |+⟩_N^⊥`.** The permutation register `K_N = (ℂ^N)° = {x : ∑ x_j = 0}` is
represented inside `ℂ^N` (coordinates `Fin N`) through the orthogonal projection
`Π_K = I − |+⟩⟨+|` (entries `δ_{nn'} − 1/N`), which every permutation matrix commutes with.
Every operator lives on the coordinate space
`ℂ^k ⊗ (ℂ^k ⊗ ℂ^m ⊗ ℂ^m ⊗ ℂ^N ⊗ ℂ^ℓ)` (index type `HI k m N ℓ = Fin k × Env k m N ℓ`, the first
factor being the output `ℂ^k`). The projection `Q_N` of (95) is extended by `0` off
`H^fin_N = … ⊗ K_N ⊗ …` (it contains the factor `Π_K`), and the controlled unitary built from the
full permutation matrices restricts to `D^σ_N` on `H^fin_N`; hence `P = D Q D*` equals `P^σ_N` on
`H^fin_N` and `0` on its orthogonal complement. The corner `P^σ_N B(H^fin_N) P^σ_N`, its states and
the channel `Φ^σ_N` are therefore reproduced exactly.

**States of the corner and the channel.** The state space of the corner `M^σ_N = P B(H) P`
(unit `P`) consists of the density matrices `ρ` with `PρP = ρ`; the Schrödinger channel (99),
`Tr(A Φ^σ_N(ω)) = ω(Γ^σ_N(A))`, sends such a `ρ` to `Tr_E ρ`, the partial trace over the
environment `E_N`. The conjugate channel `Φ̄^σ_N` is the same construction for the entrywise
conjugate projection `P̄` (its isometry is `J̄_N`), so `Φ^σ_N ⊗ Φ̄^σ_N` acts on the density matrices
of `H ⊗ H` supported in `Ran (P ⊗ P̄)` by the partial trace over `E_N ⊗ E_N`.
-/

noncomputable section

namespace SuperaddPerm

open Matrix
open scoped ComplexOrder Kronecker

/-- `ζ_n = exp(2πi/n)`. -/
def rootOfUnity (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

/-- The Weyl unitary `W^{(n)}_{a,b} = X_n^a Z_n^b` on `ℂ^n`, `X_n e_j = e_{j+1}`,
`Z_n e_j = ζ_n^j e_j` (p. 15, (70)): its `(i, j)` entry is `ζ_n^{bj}` if `i = j + a` (mod `n`)
and `0` otherwise. -/
def weyl (n : ℕ) (a b : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = j + a then rootOfUnity n ^ (b.val * j.val) else 0

/-- The Weyl–Bell vector `|α⟩_n = vec_n(W^{(n)}_α) = n^{-1/2} ∑_j ζ_n^{bj} |j + a⟩ ⊗ |j⟩`,
`α = (a, b)` (p. 5, (10); p. 15, (72), (74)). -/
def bellVec (n : ℕ) (α : Fin n × Fin n) : Fin n × Fin n → ℂ :=
  fun x => ((Real.sqrt n : ℝ) : ℂ)⁻¹ * weyl n α.1 α.2 x.1 x.2

/-- `A_k = ℤ_k²` (the residues are `Fin k` with addition mod `k`). -/
abbrev Ak (k : ℕ) := Fin k × Fin k

/-- `B_m = ℤ_m²`. -/
abbrev Bm (m : ℕ) := Fin m × Fin m

/-- The index set `Θ = ℤ_k² × ℤ_m²` (p. 5; p. 16, (85)). -/
abbrev Theta (k m : ℕ) := Ak k × Bm m

/-- The normalized trace `tr_n = Tr/n` on `M_n`. -/
def ntr {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  X.trace / n

/-- The rectangle trace identity (115) for a family `(R_ξ)_{ξ ∈ Θ} ⊆ M_ℓ`:
`tr_ℓ(R_{α₁,β₀} R*_{α₁,β₁} R_{α₀,β₁} R*_{α₀,β₀}) = 1_{α₀ = α₁ or β₀ = β₁}` (p. 19). -/
def RectangleIdentity {k m ℓ : ℕ} (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) : Prop :=
  ∀ (α₀ α₁ : Ak k) (β₀ β₁ : Bm m),
    ntr (R (α₁, β₀) * star (R (α₁, β₁)) * R (α₀, β₁) * star (R (α₀, β₀))) =
      if α₀ = α₁ ∨ β₀ = β₁ then 1 else 0

/-- A phase family as in Section 4 (p. 21): unitaries `(R_ξ)_{ξ ∈ Θ} ⊆ U(ℓ)` satisfying the
rectangle trace identity of Section 3.3. -/
def IsPhaseFamily {k m ℓ : ℕ} (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) : Prop :=
  (∀ ξ, R ξ ∈ Matrix.unitaryGroup (Fin ℓ) ℂ) ∧ RectangleIdentity R

/-- `ℓ = (k² − 1)(m² − 1) + 1` (p. 16, (87)). -/
def clockL (k m : ℕ) : ℕ :=
  (k ^ 2 - 1) * (m ^ 2 - 1) + 1

/-- The clock phase unitaries `R_{α,β} = Z_ℓ^{κ(α) µ(β)}`, `κ(a, b) = a + k b`,
`µ(c, d) = c + m d`, `Z_ℓ e_s = ω_ℓ^s e_s` (p. 5, (11); p. 16, (86)-(88)); `a, b, c, d` are the
representatives in `{0, …, k − 1}` and `{0, …, m − 1}`. -/
def clockR (k m : ℕ) : Theta k m → Matrix (Fin (clockL k m)) (Fin (clockL k m)) ℂ :=
  fun ξ => diagonal fun s => rootOfUnity (clockL k m) ^
    (s.val * ((ξ.1.1.val + k * ξ.1.2.val) * (ξ.2.1.val + m * ξ.2.2.val)))

/-- The environment index `ℂ^k ⊗ (ℂ^m ⊗ ℂ^m) ⊗ ℂ^N ⊗ ℂ^ℓ` (second `ℂ^k`, the `m`-registers, the
permutation register in `ℂ^N` and the phase register). -/
abbrev Env (k m N ℓ : ℕ) := Fin k × Fin m × Fin m × Fin N × Fin ℓ

/-- The index of `(ℂ^k ⊗ ℂ^k) ⊗ (ℂ^m ⊗ ℂ^m) ⊗ ℂ^N ⊗ ℂ^ℓ ≅ ℂ^k ⊗ E` (p. 17, (90)); the first `ℂ^k`
is the output. -/
abbrev HI (k m N ℓ : ℕ) := Fin k × Env k m N ℓ

/-- The permutation matrix `P_σ`, `P_σ e_j = e_{σ j}`. -/
def permMat {N : ℕ} (σ : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if i = σ j then 1 else 0

/-- The projection `Π_K = I − |+⟩⟨+|` of `ℂ^N` onto `K_N = |+⟩_N^⊥` (p. 17, (89)). -/
def projK (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => (if i = j then 1 else 0) - ((N : ℂ))⁻¹

/-- The entry of `|ξ⟩⟨ξ|`, `|ξ⟩ = |α⟩_k ⊗ |β⟩_m` (p. 5, (75)), on `(ℂ^k ⊗ ℂ^k) ⊗ (ℂ^m ⊗ ℂ^m)`. -/
def bellProj {k m : ℕ} (ξ : Theta k m) (i₁ i₂ : Fin k) (j₁ j₂ : Fin m)
    (i₁' i₂' : Fin k) (j₁' j₂' : Fin m) : ℂ :=
  bellVec k ξ.1 (i₁, i₂) * star (bellVec k ξ.1 (i₁', i₂')) *
    (bellVec m ξ.2 (j₁, j₂) * star (bellVec m ξ.2 (j₁', j₂')))

section Finite

variable {k m N ℓ : ℕ}

/-- The controlled unitary `D^σ_N = ∑_ξ |ξ⟩⟨ξ| ⊗ P_{σ_ξ} ⊗ R_ξ` (p. 17, (91)-(92)), with the full
permutation matrices (it restricts to `D^σ_N` on `H^fin_N`). -/
def Dmat (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (σ : Theta k m → Equiv.Perm (Fin N)) :
    Matrix (HI k m N ℓ) (HI k m N ℓ) ℂ :=
  fun x y => ∑ ξ : Theta k m,
    bellProj ξ x.1 x.2.1 x.2.2.1 x.2.2.2.1 y.1 y.2.1 y.2.2.1 y.2.2.2.1 *
      permMat (σ ξ) x.2.2.2.2.1 y.2.2.2.2.1 * R ξ x.2.2.2.2.2 y.2.2.2.2.2

/-- `Q_N = I_{k²} ⊗ (p_q ⊗ I_m) ⊗ I_{K_N} ⊗ I_ℓ` (p. 17, (94)-(95)), with
`p_q = ∑_{j < q} |e_j⟩⟨e_j|`; the identity of `K_N` is `Π_K`. -/
def Qmat (k m N ℓ q : ℕ) : Matrix (HI k m N ℓ) (HI k m N ℓ) ℂ :=
  fun x y =>
    if x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.1.val < q ∧
        x.2.2.2.1 = y.2.2.2.1 ∧ x.2.2.2.2.2 = y.2.2.2.2.2
    then projK N x.2.2.2.2.1 y.2.2.2.2.1 else 0

/-- The projection `P^σ_N = D^σ_N Q_N (D^σ_N)*` (p. 17, (95)). -/
def Pmat (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (σ : Theta k m → Equiv.Perm (Fin N)) : Matrix (HI k m N ℓ) (HI k m N ℓ) ℂ :=
  Dmat R σ * Qmat k m N ℓ q * (Dmat R σ)ᴴ

/-- `π_{k,N}(A) = (A ⊗ I_k) ⊗ I_{m²} ⊗ I_{K_N} ⊗ I_ℓ` (p. 17, (93)): `A` acts on the first
(output) factor. -/
def piK (N ℓ : ℕ) {k : ℕ} (m : ℕ) (A : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (HI k m N ℓ) (HI k m N ℓ) ℂ :=
  fun x y => if x.2 = y.2 then A x.1 y.1 else 0

/-- The Heisenberg channel `Γ^σ_N(A) = P^σ_N π_{k,N}(A) P^σ_N` (p. 17, (98)). -/
def GammaN (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (σ : Theta k m → Equiv.Perm (Fin N)) (A : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (HI k m N ℓ) (HI k m N ℓ) ℂ :=
  Pmat q R σ * piK N ℓ m A * Pmat q R σ

/-- The state space of the corner `M^σ_N = P^σ_N B(H^fin_N) P^σ_N` (unit `P^σ_N`, p. 17 (97)):
density matrices supported in `Ran P^σ_N`. -/
def cornerStates (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (σ : Theta k m → Equiv.Perm (Fin N)) : Set (Matrix (HI k m N ℓ) (HI k m N ℓ) ℂ) :=
  {ρ | IsDensity ρ ∧ Pmat q R σ * ρ * Pmat q R σ = ρ}

/-- The output body `O^σ_N = Φ^σ_N(D_{r_N})` (p. 23): the reduced states `Tr_{E_N} ρ` of the
corner states. -/
def outputBodyN (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (σ : Theta k m → Equiv.Perm (Fin N)) : Set (Matrix (Fin k) (Fin k) ℂ) :=
  ptrace2 '' cornerStates q R σ

/-- `Hmin(Φ^σ_N)`: the infimum of `H(Φ^σ_N(ω))` over all states `ω` of the corner (p. 2 (1),
p. 17 (99)). -/
def hminN (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (σ : Theta k m → Equiv.Perm (Fin N)) : ℝ :=
  sInf (WolfAreaLaw.entropy '' outputBodyN q R σ)

/-- The partial trace of `(ℂ^κ ⊗ ℂ^ε) ⊗ (ℂ^κ ⊗ ℂ^ε)` over `ℂ^ε ⊗ ℂ^ε`, with output `ℂ^κ ⊗ ℂ^κ`. -/
def ptracePair {κ ε : Type*} [Fintype ε] (X : Matrix ((κ × ε) × (κ × ε)) ((κ × ε) × (κ × ε)) ℂ) :
    Matrix (κ × κ) (κ × κ) ℂ :=
  fun a b => ∑ e : ε × ε, X ((a.1, e.1), (a.2, e.2)) ((b.1, e.1), (b.2, e.2))

/-- The input states of `Φ^σ_N ⊗ Φ̄^σ_N`: density matrices on `H ⊗ H` supported in
`Ran (P^σ_N ⊗ P̄^σ_N)` (`P̄` the entrywise conjugate, the corner of the conjugate channel). -/
def cornerPairStates (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (σ : Theta k m → Equiv.Perm (Fin N)) :
    Set (Matrix (HI k m N ℓ × HI k m N ℓ) (HI k m N ℓ × HI k m N ℓ) ℂ) :=
  {ρ | IsDensity ρ ∧
    (Pmat q R σ ⊗ₖ conjMat (Pmat q R σ)) * ρ * (Pmat q R σ ⊗ₖ conjMat (Pmat q R σ)) = ρ}

/-- `Hmin(Φ^σ_N ⊗ Φ̄^σ_N)`, the minimum output entropy of the conjugate pair (output `ℂ^k ⊗ ℂ^k`). -/
def hminPairN (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (σ : Theta k m → Equiv.Perm (Fin N)) : ℝ :=
  sInf ((fun ρ => WolfAreaLaw.entropy (ptracePair ρ)) '' cornerPairStates q R σ)

/-- Additivity is violated by the conjugate pair: `Hmin(Φ^σ_N ⊗ Φ̄^σ_N) < 2 Hmin(Φ^σ_N)`. -/
def Nonadditive (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (σ : Theta k m → Equiv.Perm (Fin N)) : Prop :=
  hminPairN q R σ < 2 * hminN q R σ

/-- `λ_max(X)` of a self-adjoint element `X` of the corner `M^σ_N` (unit `P^σ_N`): the top of its
spectrum in the corner, `max_{ω ∈ St(M^σ_N)} ω(X)` (p. 10 (36)); it is computed on `Ran P^σ_N`,
not on the whole space. -/
def lamMaxN (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (σ : Theta k m → Equiv.Perm (Fin N)) (X : Matrix (HI k m N ℓ) (HI k m N ℓ) ℂ) : ℝ :=
  sSup ((fun ρ => (ρ * X).trace.re) '' cornerStates q R σ)

/-- The self-adjoint operator-norm unit ball `{A = A* ∈ M_k : ‖A‖ ≤ 1}`. -/
def unitBallSA (k : ℕ) : Set (Matrix (Fin k) (Fin k) ℂ) :=
  {A | A.IsHermitian ∧ opNorm A ≤ 1}

/-- The one-sided error `err_N(σ_N) = sup_{A = A*, ‖A‖ ≤ 1} (λ_max(Γ^σ_N(A)) − h_{K_{k,t}}(A))`,
`t = q/m` (p. 21, (134)). -/
def errN (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (σ : Theta k m → Equiv.Perm (Fin N)) : ℝ :=
  sSup ((fun A => lamMaxN q R σ (GammaN q R σ A) - supportFn (Kbody k ((q : ℝ) / m)) A) ''
    unitBallSA k)

/-- The two-sided uniform error `sup_{A = A*, ‖A‖ ≤ 1} |λ_max(Γ^σ_N(A)) − h_{K_{k,t}}(A)|`
(p. 24, (163) and (170)). -/
def supErrN (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ)
    (σ : Theta k m → Equiv.Perm (Fin N)) : ℝ :=
  sSup ((fun A => |lamMaxN q R σ (GammaN q R σ A) - supportFn (Kbody k ((q : ℝ) / m)) A|) ''
    unitBallSA k)

/-- The normalized trace `φ_N = Tr/dim H^fin_N`, `dim H^fin_N = k²m²(N − 1)ℓ`, of an operator on
`H^fin_N` (p. 19). It is applied to operators of the form `X P^σ_N`, which vanish off `H^fin_N`. -/
def phiN (k m N ℓ : ℕ) (X : Matrix (HI k m N ℓ) (HI k m N ℓ) ℂ) : ℂ :=
  X.trace / (((k ^ 2 * m ^ 2 * ℓ : ℕ) : ℂ) * ((N : ℂ) - 1))

/-- The trace `τ^σ_N = Tr/r_N` of the corner, `r_N = k²qm(N − 1)ℓ` (p. 17, (96)-(97)). -/
def tauN (k m N ℓ q : ℕ) (X : Matrix (HI k m N ℓ) (HI k m N ℓ) ℂ) : ℂ :=
  X.trace / (((k ^ 2 * q * m * ℓ : ℕ) : ℂ) * ((N : ℂ) - 1))

/-- The projection of the environment `ℂ^k ⊗ (ℂ^m ⊗ ℂ^m) ⊗ ℂ^N ⊗ ℂ^ℓ` onto
`E_N = ℂ^k ⊗ (ℂ^m ⊗ ℂ^m) ⊗ K_N ⊗ ℂ^ℓ` (p. 17, (90)); its rank is `dim E_N`. -/
def envProj (k m N ℓ : ℕ) : Matrix (Env k m N ℓ) (Env k m N ℓ) ℂ :=
  fun x y =>
    if x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.2.2 = y.2.2.2.2
    then projK N x.2.2.2.1 y.2.2.2.1 else 0

end Finite

end SuperaddPerm


