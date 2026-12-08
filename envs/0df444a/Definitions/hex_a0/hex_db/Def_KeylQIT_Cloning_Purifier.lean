-- Prove2me | Definitions.hex_a0.hex_db.Def_KeylQIT_Cloning_Purifier
-- name    : KeylQIT_Cloning_Purifier
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:24.220557+00:00
-- url     : https://prove2.me/theorems/a0dbfe60-eaac-5bc3-9ef1-b840f7db3504
-- title:
--   The spin decomposition (7.24) of $(\mathbb C^2)^{\otimes N}$, the optimal purifier $\hat Q$ (7.49)–(7.50), $w_N(s)$ (7.47), $\dim\mathcal K_{N,s}$ (7.25), $f_1$ (7.52) and $f_{\rm all}$ (7.53)
-- statement:
--   Qubits, $\mathcal H=\mathbb C^2$.
--
--   - A **spin decomposition** (7.24) of $\mathcal H^{\otimes N}$ is a finite family of operators $V_i:\mathcal H_+^{\otimes 2s_i}\to\mathcal H^{\otimes N}$ ($2s_i\in\mathbb N$), each an isometry on the Bose subspace ($V_iS_{2s_i}=V_i$, $V_i^*V_i=S_{2s_i}$), intertwining ($U^{\otimes N}V_i=V_iU^{\otimes 2s_i}$ for all $U\in SU(2)$), with mutually orthogonal ranges ($V_i^*V_{i'}=0$ for $i\ne i'$) that span ($\sum_iV_iV_i^*=1$). Grouping the indices with equal $s$ gives $P_s\mathcal H^{\otimes N}\cong\mathcal H_s\otimes\mathcal K_{N,s}$ with $\mathcal H_s=\mathcal H_+^{\otimes 2s}$ and $U^{\otimes N}=\pi_s(U)\otimes1$; $Q_s^*(\rho)=\operatorname{tr}_{\mathcal K_{N,s}}(P_s\rho P_s)=\sum_{s_i=s}V_i^*\rho V_i$ (7.48).
--   - $\hat T^*_{2s\to M}(\rho)=\frac{d[2s]}{d[M]}S_M(\rho\otimes1)S_M$ if $M>2s$ and $\operatorname{tr}_{2s-M}\rho$ (partial trace over the first $2s-M$ factors) if $M\le2s$ (7.50).
--   - The **optimal purifier** $\hat Q:\mathcal B(\mathcal H^{\otimes M})\to\mathcal B(\mathcal H^{\otimes N})$ is the Heisenberg dual of $\hat Q^*(\rho)=\sum_i\hat T^*_{2s_i\to M}(V_i^*\rho V_i)$; on $\rho(\beta)^{\otimes N}$ this is (7.49), $\hat Q^*(\rho(\beta)^{\otimes N})=\sum_sw_N(s)\hat T^*_{2s\to M}(\rho_s(\beta))$, by (7.46).
--   - $2s$ ranges over $\{N,N-2,\dots\}\cap\mathbb N$ (7.21); $\dim\mathcal K_{N,s}=\frac{2s+1}{N/2+s+1}\binom{N}{N/2-s}$ (7.25); $w_N(s)=\frac{\sinh((2s+1)\beta)}{\sinh(\beta)(2\cosh\beta)^N}\dim\mathcal K_{N,s}$ (7.47); $\coth x=\cosh x/\sinh x$;
--     $2f_1(M,\beta,s)-1=\frac{2s+1}{2s}\coth((2s+1)\beta)-\frac1{2s}\coth\beta$ for $2s>M$ and $=\frac1{2s+2}\frac{M+2}{M}\big((2s+1)\coth((2s+1)\beta)-\coth\beta\big)$ for $2s\le M$ (7.52).
--   - $f_{\rm all}(M,\beta,s)$ of (7.53), corrected: with $c=\frac{1-e^{-2\beta}}{1-e^{-(4s+2)\beta}}$, $f_{\rm all}=\frac{2s+1}{M+1}c$ for $M\ge2s$ and $f_{\rm all}=c\binom{2s}M^{-1}\sum_{K=0}^{2s}\binom KMe^{2\beta(K-2s)}$ for $M<2s$ (the printed case conditions are exchanged and the printed exponent is $2\beta(K-s)$; see Theorem 7.2.2).
--
--   **Formalization Note** The spin $s$ is recorded by the natural number $k=2s$. The identification $P_s\mathcal H^{\otimes N}\cong\mathcal H_s\otimes\mathcal K_{N,s}$ of (7.24) is fixed only up to a unitary on $\mathcal K_{N,s}$ (and a phase on each irreducible copy); $\hat Q$ does not depend on that choice, and the theorem using it quantifies over every spin decomposition. (7.48) writes $Q_s^*[\rho(\beta)^{\otimes N}]=\rho_s(\beta)$ without the weight; the weight $w_N(s)$ appears in (7.49), as $\operatorname{tr}_{\mathcal K}(P_s\rho(\beta)^{\otimes N}P_s)=w_N(s)\rho_s(\beta)$ by (7.46).
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Subsection 7.1.3, Equations (7.21)–(7.25), pp. 97–98; Subsection 7.2.2, Equations (7.44)–(7.52), pp. 101–102

import Mathlib
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model
import Definitions.hex_46.hex_df.Def_KeylQIT_Cloning_Basic

/-!
# The spin decomposition of `(ℂ²)^{⊗N}`, the optimal purifier `Q̂` (7.49)–(7.50) and the value
# `Σ_s w_N(s) f_1(M, β, s)` of Theorem 7.2.2

Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, Subsection 7.1.3
(pp. 97–98, Equations (7.21)–(7.25)) and Subsection 7.2.2 (pp. 101–102, Equations (7.44)–(7.52)).
Qubits: `H = ℂ²`.

**Spin decomposition (7.24).** `H^{⊗N} = ⊕_s P_s H^{⊗N}` with `P_s H^{⊗N} ≅ H_s ⊗ K_{N,s}`,
`H_s = H_+^{⊗2s}` the spin-`s` irreducible representation of `SU(2)` (7.22)–(7.23) and
`U^{⊗N} ≅ π_s(U) ⊗ 1` on `P_s H^{⊗N}`. Choosing an orthonormal basis of every `K_{N,s}`, this is
the same as a finite family of isometries `V_i : H_+^{⊗2s_i} → H^{⊗N}` intertwining
`U^{⊗2s_i}` and `U^{⊗N}` for all `U ∈ SU(2)`, with mutually orthogonal ranges that together
span `H^{⊗N}`; `P_s = Σ_{s_i = s} V_i V_i^*`. This is `SpinDecomposition N` below, where an
isometry on `H_+^{⊗2s}` is a matrix `V_i` on `H^{⊗2s}` with `V_i S_{2s} = V_i` and
`V_i^* V_i = S_{2s}`. Under the identification, the instrument `Q_s` of (7.48) is
`Q_s^*(ρ) = tr_{K_{N,s}}(P_s ρ P_s) = Σ_{s_i = s} V_i^* ρ V_i`.

**The purifier (7.49)–(7.50).** `Q̂^*(ρ) = Σ_s T̂^*_{2s→M}(Q_s^*(ρ))`, with
`T̂^*_{2s→M}(ρ) = (d[2s]/d[M]) S_M (ρ ⊗ 1) S_M` for `M > 2s` and `tr_{2s−M} ρ` (partial trace over
the first `2s − M` factors) for `M ≤ 2s`. On `ρ(β)^{⊗N}` this is (7.49):
`Q̂^*(ρ(β)^{⊗N}) = Σ_s w_N(s) T̂^*_{2s→M}(ρ_s(β))`, by (7.46). The spin `s` is recorded by the
natural number `2s`.
-/

noncomputable section

namespace KeylQIT.Cloning

open Matrix MixedCloning.Optimal
open scoped Matrix

/-- **Spin decomposition (7.24)** of `H^{⊗N}`, `H = ℂ²`: a finite family of isometries
`V_i : H_+^{⊗2s_i} → H^{⊗N}` (`spin2 i = 2 s_i`) intertwining `U^{⊗2s_i}` and `U^{⊗N}` for every
`U ∈ SU(2)`, with mutually orthogonal ranges whose sum is `H^{⊗N}`. -/
structure SpinDecomposition (N : ℕ) where
  /-- The index set: pairs `(s, k)` with `k` running through an orthonormal basis of `K_{N,s}`. -/
  ι : Type
  [fintype : Fintype ι]
  /-- `2 s_i`. -/
  spin2 : ι → ℕ
  /-- The isometry `V_i : H_+^{⊗2s_i} → H^{⊗N}`, as a matrix on `H^{⊗2s_i}`. -/
  V : (i : ι) → Matrix (Word (Fin 2) N) (Word (Fin 2) (spin2 i)) ℂ
  /-- `V_i` is defined on the Bose subspace `H_+^{⊗2s_i}`. -/
  onBose : ∀ i, V i * symProjector (Fin 2) (spin2 i) = V i
  /-- `V_i` is an isometry on `H_+^{⊗2s_i}`. -/
  isometry : ∀ i, (V i)ᴴ * V i = symProjector (Fin 2) (spin2 i)
  /-- The ranges are mutually orthogonal. -/
  orthogonal : ∀ i i', i ≠ i' → (V i)ᴴ * V i' = 0
  /-- The ranges span `H^{⊗N}`. -/
  complete : ∑ i, V i * (V i)ᴴ = 1
  /-- `U^{⊗N} V_i = V_i U^{⊗2s_i}` for every `U ∈ SU(2)`. -/
  intertwines : ∀ (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (i : ι),
    tensorPower N (U : Op (Fin 2)) * V i = V i * tensorPower (spin2 i) (U : Op (Fin 2))

attribute [instance] SpinDecomposition.fintype

/-- `tr_{k−M} ρ`: the partial trace of `ρ ∈ B(H^{⊗k})` over the first `k − M` tensor factors,
`M ≤ k`. -/
def traceFirst {a : Type} [Fintype a] {k M : ℕ} (h : M ≤ k) (ρ : Op (Word a k)) :
    Op (Word a M) :=
  let glue : Word a (k - M) → Word a M → Word a k := fun z i t =>
    if ht : t.val < k - M then z ⟨t.val, ht⟩
    else i ⟨t.val - (k - M), by have := t.isLt; omega⟩
  fun i j => ∑ z : Word a (k - M), ρ (glue z i) (glue z j)

/-- `T̂^*_{2s→M}` of (7.50) on qubits, with `k = 2s`: the Werner cloner (7.41) if `M > k`, the
partial trace over the first `k − M` factors if `M ≤ k`. -/
def clonerOrTrace (k M : ℕ) : Op (Word (Fin 2) k) → Op (Word (Fin 2) M) :=
  if h : k < M then wernerSchr 2 k M h.le else traceFirst (not_lt.mp h)

/-- The Schrödinger-picture purifier `Q̂^*(ρ) = Σ_i T̂^*_{2s_i→M}(V_i^* ρ V_i)` (7.49), built
from the spin decomposition `D`. -/
def purifierSchr {N : ℕ} (D : SpinDecomposition N) (M : ℕ) (ρ : Op (Word (Fin 2) N)) :
    Op (Word (Fin 2) M) :=
  ∑ i, clonerOrTrace (D.spin2 i) M ((D.V i)ᴴ * ρ * D.V i)

/-- The optimal purifier `Q̂ : B(H^{⊗M}) → B(H^{⊗N})` (7.49) in the Heisenberg picture: the dual of
`Q̂^*`. -/
def optimalPurifier {N : ℕ} (D : SpinDecomposition N) (M : ℕ) :
    Op (Word (Fin 2) M) → Op (Word (Fin 2) N) :=
  heisenbergDual (purifierSchr D M)

/-- `coth x = cosh x / sinh x`. -/
def coth (x : ℝ) : ℝ := Real.cosh x / Real.sinh x

/-- The values of `2s` in (7.21): `2s ∈ {N, N − 2, …}`, `2s ≥ 0`, i.e. `0 ≤ 2s ≤ N` with
`2s ≡ N (mod 2)`. -/
def spinLabels (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun k => k % 2 = N % 2)

/-- `dim K_{N,s} = (2s + 1)/(N/2 + s + 1) · binom(N, N/2 − s)` (7.25), with `k = 2s`. -/
def dimK (N k : ℕ) : ℝ :=
  ((k : ℝ) + 1) / ((N : ℝ) / 2 + (k : ℝ) / 2 + 1) * (Nat.choose N ((N - k) / 2) : ℝ)

/-- `w_N(s) = sinh((2s + 1)β) / (sinh(β) (2 cosh β)^N) · dim K_{N,s}` (7.47), with `k = 2s`. -/
def weightW (N k : ℕ) (β : ℝ) : ℝ :=
  Real.sinh (((k : ℝ) + 1) * β) / (Real.sinh β * (2 * Real.cosh β) ^ N) * dimK N k

/-- `f_1(M, β, s)` of (7.52), with `k = 2s`:
`2 f_1 − 1 = ((2s+1)/(2s)) coth((2s+1)β) − (1/(2s)) coth β` for `2s > M` and
`2 f_1 − 1 = (1/(2s+2)) ((M+2)/M) ((2s+1) coth((2s+1)β) − coth β)` for `2s ≤ M`. -/
def f1 (M k : ℕ) (β : ℝ) : ℝ :=
  (1 + (if M < k then
      ((k : ℝ) + 1) / k * coth (((k : ℝ) + 1) * β) - 1 / (k : ℝ) * coth β
    else
      1 / ((k : ℝ) + 2) * (((M : ℝ) + 2) / M) *
        (((k : ℝ) + 1) * coth (((k : ℝ) + 1) * β) - coth β))) / 2

/-- `f_all(M, β, s)` of (7.53), with `k = 2s`, in the corrected form (case conditions exchanged and
the exponent `2β(K − 2s)`, see `theorem_7_2_2`): with `c = (1 − e^{−2β})/(1 − e^{−(4s+2)β})`,
`f_all = ((2s + 1)/(M + 1)) c` for `M ≥ 2s` (the Werner cloner, or nothing to do at `M = 2s`) and
`f_all = c binom(2s, M)^{−1} Σ_{K=0}^{2s} binom(K, M) e^{2β(K − 2s)}` for `M < 2s` (the partial trace). -/
def fAll (M k : ℕ) (β : ℝ) : ℝ :=
  let c := (1 - Real.exp (-2 * β)) / (1 - Real.exp (-((2 * (k : ℝ) + 2) * β)))
  if k ≤ M then ((k : ℝ) + 1) / ((M : ℝ) + 1) * c
  else c * ((Nat.choose k M : ℝ))⁻¹ *
    ∑ K ∈ Finset.range (k + 1), (Nat.choose K M : ℝ) * Real.exp (2 * β * ((K : ℝ) - k))

end KeylQIT.Cloning


