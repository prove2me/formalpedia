-- Prove2me | Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions
-- name    : OracleDistill_Constructions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:39:32.559482+00:00
-- url     : https://prove2.me/theorems/2e3e8ec7-d612-568d-8c3f-81c9cd1f5f9e
-- title:
--   Krawtchouk polynomials, the window, the truncated Gram matrix and the seed states of Constructions 2 and 3
-- statement:
--   K_k(w), R_k(w) = K_k(w)/√C(n,k), π(w) = 2^{−n}C(n,w), I(β) = 1 − H(1/2 − β), the window W, Z_W, H_{kj}, the tail and signal vectors, c = H^{−1}b, u(w), κ_d(w), q_w, β = I^{−1}(6α + α²), η = ξ(n)2^{−n(H(α)+2α)}, the Construction 3 seed (E6) (the seed state of Theorem 6) and the Construction 2 seed (27)-(28); permutation symmetry, the weight distribution, and the EOC for states entangled with a register; operator and Euclidean norms of real matrices and vectors.
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Eqs. (20)-(21), (26)-(30), pp. 11-12; Eqs. (D2)-(D3), (D12)-(D14), pp. 64-66; Eqs. (E2)-(E19), (E26), pp. 71-74

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

/-!
# Oracle Distillation — Krawtchouk polynomials and the seed states of Constructions 2 and 3

R. Shen and S. Choi, *Oracle Distillation*, arXiv:2609.31596v1: Eqs. (20)-(21), (26)-(30)
(PDF 11-12); Appendix D, Eqs. (D2)-(D3), (D12)-(D14) (PDF 64-66); Appendix E, Eqs. (E2)-(E19),
(E26) (PDF 71-74).

Weights `w` are natural numbers `0, …, n`; the binary Krawtchouk polynomial and the normalized
`R_k` are real functions of `w`.
-/

noncomputable section
open Matrix

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- The binary Krawtchouk polynomial `K_k(w) = ∑_{j=0}^{k} (-1)^j C(w,j) C(n-w,k-j)` (Eq. (D2), PDF 64). -/
def kraw (n k w : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (w.choose j : ℝ) * ((n - w).choose (k - j) : ℝ)

/-- The normalized Krawtchouk polynomial `R_k(w) = K_k(w) / √C(n,k)` (Eq. (E4), PDF 71). -/
def Rk (n k w : ℕ) : ℝ := kraw n k w / Real.sqrt (n.choose k : ℝ)

/-- The symmetric binomial distribution `π(w) = 2^{-n} C(n,w)` (Eq. (E3), PDF 71). -/
def piBin (n w : ℕ) : ℝ := (n.choose w : ℝ) / 2 ^ n

/-- The tail decay rate `I(β) = 1 - H(1/2 - β)` in bits (Eq. (E9), PDF 72). -/
def Ibeta (β : ℝ) : ℝ := 1 - H2 (1 / 2 - β)

/-- The central window `W = {w ∈ {1, …, n} : |w - n/2| < βn}` (Eq. (E7), PDF 72). -/
def InWindow (n : ℕ) (β : ℝ) (w : ℕ) : Prop :=
  1 ≤ w ∧ w ≤ n ∧ |(w : ℝ) - n / 2| < β * n

/-- `Z_W = ∑_{w ∈ W} π(w)` (Eq. (E8)). -/
def ZW (n : ℕ) (β : ℝ) : ℝ :=
  ∑ w ∈ Finset.range (n + 1), if InWindow n β w then piBin n w else 0

/-- The truncated Gram matrix `H_{kj} = ∑_{w ∈ W} π(w) R_k(w) R_j(w)`, `0 ≤ k, j ≤ 2r`
(Eq. (E17), PDF 73). -/
def Hmat (n r : ℕ) (β : ℝ) : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ :=
  Matrix.of fun k j => ∑ w ∈ Finset.range (n + 1),
    if InWindow n β w then piBin n w * Rk n k w * Rk n j w else 0

/-- The tail sum `e_k = ∑_{w ∉ W} π(w) R_k(w)` (Eq. (E19), PDF 73), for any `k`. -/
def tailSum (n : ℕ) (β : ℝ) (k : ℕ) : ℝ :=
  ∑ w ∈ Finset.range (n + 1), if InWindow n β w then 0 else piBin n w * Rk n k w

/-- The tail vector `e⃗ = (e_0, …, e_{2r})`, `e_0 = 0` (Eq. (E19)). -/
def tailVec (n r : ℕ) (β : ℝ) : Fin (2 * r + 1) → ℝ :=
  fun k => if k.val = 0 then 0 else tailSum n β k

/-- The signal vector `s⃗`, `s_k = -(η Z_W/(1-η)) R_k(0)`, `s_0 = 0` (Eq. (E19)). -/
def signalVec (n r : ℕ) (β η : ℝ) : Fin (2 * r + 1) → ℝ :=
  fun k => if k.val = 0 then 0 else -(η * ZW n β / (1 - η)) * Rk n k 0

/-- The coefficient vector `c⃗ = H^{-1} b⃗`, `b⃗ = e⃗ + s⃗` (Eq. (E18), PDF 73; Lemma 29 makes `H`
invertible for large `n`). -/
def coefC (n r : ℕ) (β η : ℝ) : Fin (2 * r + 1) → ℝ :=
  (Hmat n r β)⁻¹ *ᵥ (tailVec n r β + signalVec n r β η)

/-- The multiplicative correction `u(w) = ∑_{j=0}^{2r} c_j R_j(w)` (Eq. (E12), PDF 72). -/
def uCorr (n r : ℕ) (β η : ℝ) (w : ℕ) : ℝ := ∑ j, coefC n r β η j * Rk n j w

/-- The diagonal reproducing kernel `κ_d(w) = ∑_{i=0}^{d} R_i(w)²` (PDF 74). -/
def kappa (n d w : ℕ) : ℝ := ∑ i ∈ Finset.range (d + 1), Rk n i w ^ 2

/-- `q_w = π_W(w)(1 + u(w))` on the window, `0` elsewhere (Eqs. (E8), (E12)). -/
def qWin (n r : ℕ) (β η : ℝ) (w : ℕ) : ℝ :=
  if InWindow n β w then piBin n w / ZW n β * (1 + uCorr n r β η w) else 0

/-- `β = I^{-1}(6α + α²)` (Eq. (E26), PDF 74): the unique `β ∈ (0, 1/2)` with `I(β) = 6α + α²`
for `0 < α ≤ 0.16`, written as a supremum. -/
def betaC (α : ℝ) : ℝ := sSup {β : ℝ | β ∈ Set.Ico 0 (1 / 2) ∧ Ibeta β ≤ 6 * α + α ^ 2}

/-- The matched query power of Construction 3, `η = ξ(n) 2^{-n(H(α) + 2α)}` (Eqs. (30), (E26)). -/
def eta3 (n : ℕ) (α : ℝ) (ξ : ℕ → ℝ) : ℝ := ξ n * (2 : ℝ) ^ (-((n : ℝ) * (H2 α + 2 * α)))

/-- The weight distribution of Construction 3: `p_0 = η`, `p_w = (1-η) q_w` for `w ≥ 1`
(Eq. (E6), PDF 72), at `r = ⌊αn⌋`, `β = I^{-1}(6α+α²)`, `η = ξ(n) 2^{-n(H(α)+2α)}` (Eq. (E26)). -/
def c3Weight (n : ℕ) (α : ℝ) (ξ : ℕ → ℝ) (w : ℕ) : ℝ :=
  if w = 0 then eta3 n α ξ
  else (1 - eta3 n α ξ) * qWin n (Nat.floor (α * n)) (betaC α) (eta3 n α ξ) w

/-- The seed state of Construction 3 (= "the seed state of Theorem 6"), Eq. (E6):
`|Θ_s⟩ = √η |D^n_0⟩ + √(1-η) ∑_{w ≥ 1} √q_w |D^n_w⟩`, i.e. amplitude `√(p_{|z|} / C(n,|z|))` on
`|z⟩`. -/
def c3Seed (n : ℕ) (α : ℝ) (ξ : ℕ → ℝ) : Bits n → ℂ :=
  fun z => (Real.sqrt (c3Weight n α ξ (weight z) / (n.choose (weight z) : ℝ)) : ℂ)

/-- The seed state of Construction 2 (Eqs. (27)-(28), PDF 12): the pure state carrying the diagonal
of `ρ = 2^{-n}(I + M_{2r}^{-1} ∑_{|a| > 2r} Z^a)`,
`|Θ_s⟩ = ∑_z √⟨z|ρ|z⟩ |z⟩`. -/
def c2Seed (n r : ℕ) : Bits n → ℂ :=
  fun z => (Real.sqrt ((1 + ((Mr n (2 * r) : ℝ))⁻¹ *
    ∑ a : Bits n, if 2 * r < weight a then (-1 : ℝ) ^ dotB a z else 0) / 2 ^ n) : ℂ)

/-- A permutation-symmetric state on `n` qubits, possibly entangled with a register `E`:
invariant under every permutation of the `n` qubits (Lemma 25, PDF 64; Eq. (21)). -/
def PermSymmetric {n : ℕ} {E : Type} (ψ : Bits n × E → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (z : Bits n) (e : E), ψ (z ∘ σ, e) = ψ (z, e)

/-- The weight distribution `p_w = ⟨ψ|Π_w|ψ⟩` (Lemma 25). -/
def weightDist {n : ℕ} {E : Type} [Fintype E] (ψ : Bits n × E → ℂ) (w : ℕ) : ℝ :=
  ∑ ze : Bits n × E, if weight ze.1 = w then ‖ψ ze‖ ^ 2 else 0

/-- The EOC (A2) for a state on `n` qubits entangled with `E`, `Z` strings acting on the `n` qubits:
`⟨ψ| Z^a Z^b ⊗ I |ψ⟩ = δ_{a,b}` for `|a|, |b| ≤ r`. -/
def EOCext {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (ψ : Bits n × E → ℂ) (r : ℕ) : Prop :=
  ∀ a b : Bits n, weight a ≤ r → weight b ≤ r →
    ip ψ ((zOn (E := E) a * zOn b) *ᵥ ψ) = if a = b then 1 else 0

/-- The operator norm `‖M‖_op` (largest singular value) of a real square matrix (Table IV, PDF 28). -/
def opNormR {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖

/-- The Euclidean norm of a real vector. -/
def vnormR {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

end OracleDistill


