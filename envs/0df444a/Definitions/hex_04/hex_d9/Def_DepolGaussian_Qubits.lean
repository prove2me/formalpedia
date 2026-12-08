-- Prove2me | Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits
-- name    : DepolGaussian_Qubits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:43:56.02199+00:00
-- url     : https://prove2.me/theorems/04d92796-92b7-51e4-b554-23bebf4827f0
-- title:
--   Depolarizing channel, Dicke basis, $S_n(A)$, loss and cloning channels, Schur–Weyl sectors, $p_N$, $q_N$, $\pi_s$ and the conditional channels $\Phi^\eta_{M\to N}$, $\Theta_{N,\eta}$
-- statement:
--   $n$ qubits carry $(\mathbb C^2)^{\otimes n}$ with basis $|x\rangle$, $x\in\{0,1\}^n$; $A^{\otimes n}$ has entries $\prod_iA_{x_iy_i}$ and $\Phi^{\otimes n}(Y)=\sum_{x',y'}Y_{x'y'}\bigotimes_i\Phi(|x'_i\rangle\langle y'_i|)$ for a linear map $\Phi$ on $2\times2$ matrices.
--
--   - The **qubit depolarizing channel** $\mathcal D_\eta(X)=\eta X+(1-\eta)\operatorname{Tr}(X)I_2/2$ (transmissivity $\eta$), $a=(1+\eta)/2$, $b=(1-\eta)/2$.
--   - **Dicke states** $|D^n_k\rangle=\binom nk^{-1/2}\sum_{|x|=k}|x\rangle$, $k=0,\dots,n$ (excitation number $k$), an orthonormal basis of the symmetric subspace $\mathrm{Sym}^n(\mathbb C^2)$; operators on $\mathrm{Sym}^n(\mathbb C^2)$ are written in this basis, $V:|k\rangle\mapsto|D^n_k\rangle$, $P_n=VV^\dagger$; $S_n(A)=A^{\otimes n}|_{\mathrm{Sym}^n}=V^\dagger A^{\otimes n}V$.
--   - The **loss channel** $L_{M\to s}(X)=\operatorname{Tr}_{M-s}X$ (partial trace of the last $M-s$ qubits) and the **universal cloner** $C_{s\to N}(Y)=\frac{s+1}{N+1}P_N(Y\otimes I_2^{\otimes(N-s)})P_N$.
--   - **Sectors** $N\in\{0,\dots,M\}$, $N\equiv M\pmod 2$; $m_{M,N}=\binom M{(M-N)/2}-\binom M{(M-N)/2-1}$ with $\binom M{-1}=0$; the **isotypic projector** $\Pi_\lambda$, $\lambda=((M+N)/2,(M-N)/2)$, is the orthogonal projector onto the total-spin eigenspace $\{v:J^2v=\tfrac N2(\tfrac N2+1)v\}$, $J_\alpha=\tfrac12\sum_i\sigma_\alpha^{(i)}$.
--   - $q_N=\sum_{k=0}^Na^{N-k}b^k$, $p_N=m_{M,N}(ab)^{(M-N)/2}q_N$ (Eq. (II.3); equal to Eq. (9) for $\eta>0$), $\pi_s=\binom{N+1}{s+1}(2\eta)^{s+1}(1-\eta)^{N-s}/((1+\eta)^{N+1}-(1-\eta)^{N+1})$.
--   - The **conditional channel** $\Phi^\eta_{M\to N}(X)=\frac{m_{M,N}}{p_N}J_N^\dagger\mathcal D_\eta^{\otimes M}(X)J_N$, where $J_N\varphi=\varphi\otimes|\Psi^-\rangle^{\otimes(M-N)/2}$ (Dicke state on the first $N$ qubits, singlets $|\Psi^-\rangle=(|01\rangle-|10\rangle)/\sqrt2$ on the remaining pairs) is a GL(2)-equivariant copy of $Q_{M,N}\cong\mathrm{Sym}^N(\mathbb C^2)$ inside the isotypic component: it is the normalized block $\Psi^\eta_{M\to N}/p_N$ of Eq. (7). When $p_N=0$ ($\eta=1$, $N<M$) it is the replacement channel $X\mapsto\operatorname{Tr}(X)|D^N_0\rangle\langle D^N_0|$.
--   - $\Theta_{N,\eta}(X)=q_N^{-1}P_N\mathcal D_\eta^{\otimes N}(X)P_N$ on $L(\mathrm{Sym}^N(\mathbb C^2))$.
--
--   **Formalization Note** The singlet realization of $\Phi^\eta_{M\to N}$ is an encoding of Eq. (7): $g^{\otimes M}J_N=\det(g)^{(M-N)/2}J_NS_N(g)$, so by Schur's lemma the compression of the $N$-block of $\mathcal D_\eta^{\otimes M}(X)$ to any equivariant copy of $Q_{M,N}$ gives the same operator; Theorem 1 asserts the block decomposition with this $\Phi$. The replacement channel on zero-probability blocks is a convention for a block the paper leaves undefined (its coefficient in Eq. (8) is $0$); every theorem about $\Phi$ itself assumes $p_N>0$. $p_N$ is defined in the form (II.3), which needs no division by $\eta$.
-- source:
--   R. G. Ahmed, S. Bhalerao, S. Lee, F. Leditzky, D. Leung, L. Schaeffer, G. Smith, A depolarizing choir sings in Gaussian harmony, arXiv:2609.39747v3, Eq. (1) p. 1; Eqs. (2)-(7) p. 2; Eqs. (9), (11) p. 3; Eqs. (I.1)-(I.9), (I.12)-(I.13) pp. 8-10; Eqs. (II.2)-(II.3) p. 12; Definitions II.4-II.5 p. 13; Eq. (II.11) p. 14

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators

set_option autoImplicit false

open scoped ComplexConjugate

/-!
# Qubits, the depolarizing channel, symmetric subspaces and the conditional channels

Ahmed et al., *A depolarizing choir sings in Gaussian harmony*, arXiv:2609.39747v3:
Eq. (1) p. 1 and (I.12) p. 9 (`D_η`); Eqs. (2)–(5) p. 2 and (I.1)–(I.9) pp. 8–9 (Schur–Weyl
sectors, `m_{M,N}`, Dicke states, `S_n(A)`, isotypic projectors); Eq. (6) and Definitions II.4,
II.5 p. 13 (`L_{M→s}`, `C_{s→N}`); Eqs. (7), (9) pp. 2–3, (II.2)–(II.3) p. 12 (`q_N`, `p_N`);
Eqs. (11) p. 3 and (II.11) p. 14 (`π_s`, `Θ_{N,η}`).

Conventions.
* `n` qubits: `(ℂ²)^{⊗n} = ℂ^{Fin n → Fin 2}`, basis `|x⟩`, `x` a bit string.
* `A^{⊗n}` is `tpow A n`; the `n`-fold tensor power of a linear map `Φ` on `2 × 2` matrices is
  `mapTpow Φ n`.
* An operator on the symmetric subspace `Symⁿ(ℂ²)` is written in the orthonormal Dicke basis
  `|Dⁿ_k⟩`, `k = 0, …, n` (Eq. (I.7)): `L(Symⁿ(ℂ²)) = Matrix (Fin (n+1)) (Fin (n+1)) ℂ`, and
  `symLift n X = V X V†` is the same operator on `(ℂ²)^{⊗n}` (`V` the isometry `|k⟩ ↦ |Dⁿ_k⟩`);
  `symRestrict n Y = V† Y V = P_n Y P_n` read in the Dicke basis.
* `η` is the transmissivity, `a = (1+η)/2`, `b = (1−η)/2` (Eq. (I.13)).
-/

noncomputable section

namespace DepolGaussian

attribute [local instance] Classical.propDecidable

/-- `A^{⊗n}` for a `2 × 2` matrix `A`: `⟨x|A^{⊗n}|y⟩ = ∏ᵢ A_{xᵢ yᵢ}`. -/
def tpow (A : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y => ∏ i, A (x i) (y i)

/-- The `n`-fold tensor power `Φ^{⊗n}` of a linear map `Φ` on `L(ℂ²)`:
`Φ^{⊗n}(Y) = ∑_{x',y'} Y_{x'y'} ⊗ᵢ Φ(|x'ᵢ⟩⟨y'ᵢ|)`. -/
def mapTpow (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ)
    (Y : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y => ∑ x', ∑ y', Y x' y' * ∏ i, Φ (Matrix.single (x' i) (y' i) 1) (x i) (y i)

/-- The qubit depolarizing channel with transmissivity `η` (Eq. (1), (I.12)):
`D_η(X) = η X + (1 − η) Tr(X) I₂/2`, on all `2 × 2` matrices. -/
def depol (η : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (η : ℂ) • X + (((1 - η) / 2 : ℝ) * X.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- `a = (1+η)/2` (Eq. (I.13)). -/
def aη (η : ℝ) : ℝ := (1 + η) / 2

/-- `b = (1−η)/2` (Eq. (I.13)). -/
def bη (η : ℝ) : ℝ := (1 - η) / 2

/-- Hamming weight `|x|` (excitation number) of a bit string. -/
def weight {n : ℕ} (x : Fin n → Fin 2) : ℕ := (Finset.univ.filter (fun i => x i = 1)).card

/-- Dicke state `|Dⁿ_k⟩ = C(n,k)^{−1/2} ∑_{|x| = k} |x⟩` (Eq. (5), (I.7)). -/
def dicke (n k : ℕ) (x : Fin n → Fin 2) : ℂ :=
  if weight x = k then ((Real.sqrt (n.choose k))⁻¹ : ℝ) else 0

/-- The isometry `V : ℂ^{n+1} → (ℂ²)^{⊗n}`, `|k⟩ ↦ |Dⁿ_k⟩`, onto `Symⁿ(ℂ²)`. -/
def dickeIso (n : ℕ) : Matrix (Fin n → Fin 2) (Fin (n + 1)) ℂ :=
  fun x k => dicke n k x

/-- An operator on `Symⁿ(ℂ²)` (Dicke basis) as an operator on `(ℂ²)^{⊗n}`: `V X V†`. -/
def symLift (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  dickeIso n * X * (dickeIso n).conjTranspose

/-- `P_n Y P_n` read in the Dicke basis: `V† Y V`. -/
def symRestrict (n : ℕ) (Y : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (dickeIso n).conjTranspose * Y * dickeIso n

/-- The projector `P_n = V V†` onto `Symⁿ(ℂ²)`. -/
def symProj (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  dickeIso n * (dickeIso n).conjTranspose

/-- `S_n(A) = A^{⊗n}|_{Symⁿ(ℂ²)}` in the Dicke basis (Eq. (I.8); `S_0(A) = 1`). -/
def Sn (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  symRestrict n (tpow A n)

/-- Partial trace over the last `M − s` qubits, `Tr_{M−s} : L((ℂ²)^{⊗M}) → L((ℂ²)^{⊗s})`
(for `s ≤ M`): `⟨a|Tr_{M−s} Y|b⟩ = ∑_c ⟨a c|Y|b c⟩`. -/
def ptraceLast (M s : ℕ) (Y : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ) :
    Matrix (Fin s → Fin 2) (Fin s → Fin 2) ℂ :=
  fun a b => ∑ x, ∑ y,
    if (∀ i : Fin M, ∀ h : (i : ℕ) < s, x i = a ⟨i, h⟩ ∧ y i = b ⟨i, h⟩) ∧
        (∀ i : Fin M, s ≤ (i : ℕ) → x i = y i) then Y x y else 0

/-- `Y ⊗ I₂^{⊗(N−s)}`: an operator on the first `s` of `N` qubits, extended by the identity
(for `s ≤ N`). -/
def extendId (s N : ℕ) (Y : Matrix (Fin s → Fin 2) (Fin s → Fin 2) ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  fun x y => ∑ a, ∑ b,
    if (∀ i : Fin N, ∀ h : (i : ℕ) < s, x i = a ⟨i, h⟩ ∧ y i = b ⟨i, h⟩) ∧
        (∀ i : Fin N, s ≤ (i : ℕ) → x i = y i) then Y a b else 0

/-- The loss channel `L_{M→s}(X) = Tr_{M−s} X : L(Sym^M(ℂ²)) → L(Sym^s(ℂ²))` (Eq. after (5),
Definition II.4), in the Dicke bases; `s ≤ M`. -/
def loss (M s : ℕ) (X : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  symRestrict s (ptraceLast M s (symLift M X))

/-- The optimal universal cloner `C_{s→N}(Y) = (s+1)/(N+1) P_N (Y ⊗ I₂^{⊗(N−s)}) P_N :
L(Sym^s(ℂ²)) → L(Sym^N(ℂ²))` (Eq. (6), Definition II.5), in the Dicke bases; `s ≤ N`. -/
def cloner (s N : ℕ) (X : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (((s + 1 : ℝ) / (N + 1) : ℝ) : ℂ) • symRestrict N (extendId s N (symLift s X))

/-! ## Schur–Weyl sectors -/

/-- The spin sectors of `M` qubits: `N ∈ {0, …, M}` with `N ≡ M (mod 2)` (p. 2; (I.1)),
`N ↔ λ = ((M+N)/2, (M−N)/2)`. -/
def Sector (M : ℕ) : Type := {N : Fin (M + 1) // (N : ℕ) % 2 = M % 2}

instance (M : ℕ) : Fintype (Sector M) := by unfold Sector; infer_instance

instance (M : ℕ) : DecidableEq (Sector M) := by unfold Sector; infer_instance

/-- `m_{M,N} = dim P_{M,N} = C(M, (M−N)/2) − C(M, (M−N)/2 − 1)`, with `C(M, −1) = 0`
(Eq. (3), (I.5)). -/
def multN (M N : ℕ) : ℕ :=
  M.choose ((M - N) / 2) - (if (M - N) / 2 = 0 then 0 else M.choose ((M - N) / 2 - 1))

/-- Pauli matrices `σ_x, σ_y, σ_z`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli `σ_y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- Pauli `σ_z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- A single-qubit operator `A` acting on qubit `i` of `M`: `I ⊗ ⋯ ⊗ A ⊗ ⋯ ⊗ I`. -/
def siteOp (M : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin M) :
    Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ :=
  fun x y => A (x i) (y i) * if (∀ j, j ≠ i → x j = y j) then 1 else 0

/-- Total spin component `J_α = ½ ∑ᵢ σ_α^{(i)}`. -/
def totalSpin (M : ℕ) (σ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ :=
  (1 / 2 : ℂ) • ∑ i, siteOp M σ i

/-- Total-spin Casimir `J² = J_x² + J_y² + J_z²` on `(ℂ²)^{⊗M}`. -/
def casimir (M : ℕ) : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ :=
  totalSpin M pauliX * totalSpin M pauliX + totalSpin M pauliY * totalSpin M pauliY +
    totalSpin M pauliZ * totalSpin M pauliZ

/-- The isotypic projector `Π_λ` (`λ = ((M+N)/2, (M−N)/2)`) onto `Q_{M,N} ⊗ P_{M,N}` in the
Schur–Weyl decomposition (2), (I.4): the orthogonal projector onto the total-spin-`N/2`
eigenspace `{v : J² v = (N/2)(N/2 + 1) v}` of `(ℂ²)^{⊗M}`. -/
def isoProj (M N : ℕ) : Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ :=
  Matrix.toEuclideanLin.symm
    ((LinearMap.ker (Matrix.toEuclideanLin
        (casimir M - (((N : ℂ) / 2) * ((N : ℂ) / 2 + 1)) • 1))).starProjection :
      EuclideanSpace ℂ (Fin M → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin M → Fin 2))

/-! ## The scalars `q_N`, `p_N`, `π_s` -/

/-- `q_N = Tr S_N(diag(a,b)) = ∑_{k=0}^N a^{N−k} b^k` (Eq. (II.2)); `= (a^{N+1} − b^{N+1})/η`
for `η > 0`. -/
def qN (η : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), aη η ^ (N - k) * bη η ^ k

/-- The sector probability `p_N = m_{M,N} (ab)^{(M−N)/2} q_N` (Eq. (II.3); equal to Eq. (9) for
`η > 0`, see Theorem 1, and to `m_{M,N}(N+1)/2^M` at `η = 0`, Eq. (II.4)). -/
def pN (η : ℝ) (M N : ℕ) : ℝ :=
  (multN M N : ℝ) * (aη η * bη η) ^ ((M - N) / 2) * qN η N

/-- The retained-qubit distribution
`π_s = C(N+1, s+1) (2η)^{s+1} (1−η)^{N−s} / ((1+η)^{N+1} − (1−η)^{N+1})` (Eq. (11), (II.14));
used for `η > 0`. -/
def piS (η : ℝ) (N s : ℕ) : ℝ :=
  ((N + 1).choose (s + 1) : ℝ) * (2 * η) ^ (s + 1) * (1 - η) ^ (N - s) /
    ((1 + η) ^ (N + 1) - (1 - η) ^ (N + 1))

/-! ## The conditional channels `Φ^η_{M→N}` -/

/-- The two-qubit singlet `|Ψ⁻⟩ = (|01⟩ − |10⟩)/√2`. -/
def singlet (i j : Fin 2) : ℂ :=
  if i = 0 ∧ j = 1 then ((Real.sqrt 2)⁻¹ : ℝ) else if i = 1 ∧ j = 0 then -((Real.sqrt 2)⁻¹ : ℝ)
    else 0

/-- The equivariant isometry `J_N : Sym^N(ℂ²) → (ℂ²)^{⊗M}`, `φ ↦ φ ⊗ |Ψ⁻⟩^{⊗(M−N)/2}` (Dicke
basis on the first `N` qubits, singlets on the pairs `(N+2p, N+2p+1)`), for a sector `N` of `M`.
It satisfies `g^{⊗M} J_N = det(g)^{(M−N)/2} J_N S_N(g)`, so its range is a copy of `Q_{M,N}`
inside the isotypic component `Q_{M,N} ⊗ P_{M,N}` (Eqs. (2), (4)). -/
def singletIso (M N : ℕ) : Matrix (Fin M → Fin 2) (Fin (N + 1)) ℂ :=
  fun x k =>
    let bit : ℕ → Fin 2 := fun j => if h : j < M then x ⟨j, h⟩ else 0
    dicke N k (fun i : Fin N => bit i) *
      ∏ p : Fin ((M - N) / 2), singlet (bit (N + 2 * p)) (bit (N + 2 * p + 1))

/-- The conditional channel `Φ^η_{M→N} : L(Sym^M(ℂ²)) → L(Sym^N(ℂ²))` of Eqs. (7)–(8):
the block of `D_η^{⊗M}(X)` on the sector `N` is `Ψ^η_{M→N}(X) ⊗ I_{M,N}/m_{M,N}` and
`Φ^η_{M→N} = Ψ^η_{M→N}/p_N`; reading `Ψ` through the equivariant copy `J_N` of `Q_{M,N}`,
`Φ^η_{M→N}(X) = (m_{M,N}/p_N) J_N† D_η^{⊗M}(X) J_N`. On a block of probability `p_N = 0`
(only `η = 1`, `N < M`) the channel is not determined by (8); it is then fixed to the
replacement channel `X ↦ Tr(X) |D^N_0⟩⟨D^N_0|`. -/
def condChannel (η : ℝ) (M N : ℕ) (X : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  if pN η M N = 0 then X.trace • Matrix.single 0 0 1
  else (((multN M N : ℝ) / pN η M N : ℝ) : ℂ) •
    ((singletIso M N).conjTranspose * mapTpow (depol η) M (symLift M X) * singletIso M N)

/-- `Θ_{N,η}(X) = q_N^{−1} P_N D_η^{⊗N}(X) P_N` on `L(Sym^N(ℂ²))` (Eq. (II.11), main text
p. 3), in the Dicke basis. -/
def theta (η : ℝ) (N : ℕ) (X : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  ((qN η N)⁻¹ : ℂ) • symRestrict N (mapTpow (depol η) N (symLift N X))

end DepolGaussian


