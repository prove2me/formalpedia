-- Prove2me | Definitions.hex_f3.hex_c3.Def_ObfArbQC_SPRU_Defs
-- name    : ObfArbQC_SPRU_Defs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:20.407583+00:00
-- url     : https://prove2.me/theorems/f3c373bc-eb3f-5b39-8587-aebf225c5ee7
-- title:
--   sPRU(D), approximate restricted 2-designs, D_3fold and S-preserving strong PRUs (Definitions 3.2, 3.3, 3.6, 3.13, 3.14)
-- statement:
--   The objects of Section 3, with $S=\mathrm{span}\{|x\rangle:x\in\{0,1\}^n\setminus[d]\}$, so $S^\perp=\mathrm{span}\{|x\rangle:x\in[d]\}$.
--
--   1. **Definition 3.3.** For a distribution $\mathfrak D$ over $\mathcal U(d)$, $\mathsf{sPRU}(\mathfrak D)$ outputs $\mathcal O=D\,P_\pi F_f\,C$ for a uniform permutation $\pi$ of $[d]$, a uniform $f\in\{0,1,2\}^d$ and independent $C,D\leftarrow\mathfrak D$, where $P_\pi=\sum_x|\pi(x)\rangle\langle x|$ and $F_f=\sum_x e^{2\pi i f(x)/3}|x\rangle\langle x|$.
--   2. **Definition 3.6.** $\mathfrak D$ is an **$\epsilon$-approximate $O$-restricted unitary 2-design** if
--   $$\big\|\mathbb E_{\mathfrak D}[C^{\otimes 2}OC^{\dagger,\otimes 2}]-\mathbb E_{\mu^{\mathsf{Haar}}_d}[C^{\otimes 2}OC^{\dagger,\otimes 2}]\big\|_{\mathsf{op}}\le\epsilon\quad(3),\qquad \big\|\mathbb E_{\mathfrak D}[C^{\dagger,\otimes 2}OC^{\otimes 2}]-\mathbb E_{\mu^{\mathsf{Haar}}_d}[C^{\dagger,\otimes 2}OC^{\otimes 2}]\big\|_{\mathsf{op}}\le\epsilon\quad(4).$$
--   3. **Definition 3.13.** A distribution over $n$-qubit unitaries is an **$S$-preserving $\epsilon$-approximate $O$-restricted 2-design** if every $U$ in it is $1_S\oplus U_{S^\perp}$ and the law of $U_{S^\perp}$ is an $\epsilon$-approximate $O$-restricted 2-design over $\mathcal U(S^\perp)\cong\mathcal U(d)$.
--   4. **Definition 3.14.** With $\omega_d=e^{2\pi i/d}$, $Z_f|x\rangle=\omega_d^{f(x)}|x\rangle$ and $H_d|x\rangle=d^{-1/2}\sum_{y\in[d]}\omega_d^{xy}|y\rangle$ for $x\in[d]$, both acting as the identity on $|x\rangle$, $x\notin[d]$; $\mathfrak D_{\mathsf{3fold}}$ is the uniform distribution of $Z_{f_3}H_dZ_{f_2}H_dZ_{f_1}$ over independent uniform $f_1,f_2,f_3:[d]\to[d]$.
--   5. **Definition 3.2.** An **$S$-preserving strong pseudorandom unitary** is a keyed family $\{\mathsf{spsPRU}_k\}_{k\in K}$ of $n$-qubit unitaries with (efficiency) a polynomial-time quantum circuit which, given $k$, implements $\mathsf{spsPRU}_k$ up to inverse-exponential diamond error; ($S$-preserving) $\mathsf{spsPRU}_k|v\rangle=|v\rangle$ for $v\in S$; (pseudorandomness) for every polynomial-time adversary with forward and inverse queries in any order
--   $$\Big|\Pr_{k\leftarrow K}\big[1\leftarrow\mathcal A^{\mathsf{spsPRU}_k,\mathsf{spsPRU}_k^\dagger}\big]-\Pr_{U\leftarrow\mu^{\mathsf{Haar}}_{S^\perp}}\big[1\leftarrow\mathcal A^{U,U^\dagger}\big]\Big|\le\mathsf{negl}(n).$$
--   The strong PRU of [MH25] is the case $S=\{0\}$, $d=2^n$. Finally $d=n^{\omega(1)}$ means $d(n)\ge n^c$ for all large $n$, for every $c$.
--
--   **Formalization Note** Keys are bit strings of polynomial length; the circuit generator receives $(1^n,d(n),k)$; inverse-exponential error is read as diamond error at most $2^{-n}$; adversaries are non-uniform polynomial-size circuits. "Every $U$ in the support" is read almost surely. In $\mathfrak D_{\mathsf{3fold}}$, a product that were not unitary would be replaced by the identity; $Z_f$ and $H_d$ are unitary, so this never happens.
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Definitions 3.2, 3.3, 3.6, 3.13, 3.14, pp. 13-15, 19-20 (PDF 13-15, 19-20)

import Mathlib
import Definitions.hex_4a.hex_81.Def_ObfArbQC_Prelim_Query
import Definitions.hex_84.hex_9d.Def_ObfArbQC_Prelim_Compute

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-! # Subspace-preserving strong pseudorandom unitaries (Section 3, pp. 13-22)

Huang, Tang, arXiv:2601.08969v2, Definitions 3.2, 3.3, 3.6, 3.13, 3.14.

Throughout Section 3, `S = span{|x⟩ : x ∈ {0,1}^n ∖ [d]}`, so that `S^⊥ = span{|x⟩ : x ∈ [d]}`
(p. 14: "We only focus on subspaces of the form `S = span{|x⟩}_{x∈{0,1}^n∖[d]}`"). In Lean
`S^⊥` is the coordinate subspace on `lowCoords n d`. -/

/-! ## The `sPRU(D)` distribution (Definition 3.3, p. 14) -/

/-- `P_π = Σ_{x∈[d]} |π(x)⟩⟨x|`. -/
def permMat {d : ℕ} (π : Equiv.Perm (Fin d)) : Op (Fin d) := fun y x => if y = π x then 1 else 0

/-- `F_f = Σ_{x∈[d]} e^{2π i f(x)/3} |x⟩⟨x|` for `f : [d] → {0,1,2}`. -/
def phase3 {d : ℕ} (f : Fin d → Fin 3) : Op (Fin d) :=
  Matrix.diagonal fun x => Complex.exp (2 * Real.pi * Complex.I * ((f x : ℕ) : ℂ) / 3)

/-- **Definition 3.3** (p. 14), as an expectation: `E_{O ← sPRU(D)}[g(O)]`, where
`O = D · P_π · F_f · C` for a uniformly random permutation `π ∈ Sym_d`, a uniformly random
`f ∈ {0,1,2}^d` and two independent samples `C, D ← 𝔇`. -/
def sPRUExp {d : ℕ} (D : Measure (UGrp (Fin d))) (g : Op (Fin d) → ℝ) : ℝ :=
  avg fun π : Equiv.Perm (Fin d) => avg fun f : Fin d → Fin 3 =>
    ∫ C : UGrp (Fin d), ∫ D' : UGrp (Fin d),
      g ((D' : Op (Fin d)) * permMat π * phase3 f * (C : Op (Fin d))) ∂D ∂D

/-! ## Approximate restricted 2-designs (Definitions 3.6 and 3.13, pp. 15, 19) -/

/-- **Definition 3.6** (p. 15): `𝔇` over `U(ι)` is an **`ε`-approximate `O`-restricted unitary
2-design** if both
`‖E_{C∼𝔇}[C^{⊗2} O C^{†,⊗2}] − E_{C∼μ^Haar}[C^{⊗2} O C^{†,⊗2}]‖_op ≤ ε` (3) and
`‖E_{C∼𝔇}[C^{†,⊗2} O C^{⊗2}] − E_{C∼μ^Haar}[C^{†,⊗2} O C^{⊗2}]‖_op ≤ ε` (4). -/
def IsApproxRestricted2Design {ι : Type} [Fintype ι] [DecidableEq ι] (D : Measure (UGrp ι))
    (O : Op (ι × ι)) (ε : ℝ) : Prop :=
  opNorm (twirlFwd D O - twirlFwd (haarU ι) O) ≤ ε ∧
    opNorm (twirlInv D O - twirlInv (haarU ι) O) ≤ ε

/-- The restriction `U_{S^⊥}` of an `n`-qubit operator to `S^⊥ = span{|x⟩ : x ∈ [d]}`, as a
`d × d` matrix in the basis `|0⟩, …, |d−1⟩` (binary identification). -/
def resLow {n : ℕ} (d : ℕ) (U : QOp n) : Op (Fin d) :=
  fun i j => U (bitsOfNat n i) (bitsOfNat n j)

/-- The 2-wise twirl `E_{U∼𝔇}[U_{S^⊥}^{⊗2} X U_{S^⊥}^{†,⊗2}]` of the restricted distribution
`𝔇|_{S^⊥}`, entrywise. -/
def twirlFwdRes {n : ℕ} (d : ℕ) (D : Measure (UGrp (Bits n))) (X : Op (Fin d × Fin d)) :
    Op (Fin d × Fin d) :=
  fun p q => ∫ U : UGrp (Bits n),
    ((resLow d (U : QOp n) ⊗ₖ resLow d (U : QOp n)) * X *
      (resLow d (U : QOp n) ⊗ₖ resLow d (U : QOp n))ᴴ) p q ∂D

/-- The inverse 2-wise twirl `E_{U∼𝔇}[U_{S^⊥}^{†,⊗2} X U_{S^⊥}^{⊗2}]` of `𝔇|_{S^⊥}`. -/
def twirlInvRes {n : ℕ} (d : ℕ) (D : Measure (UGrp (Bits n))) (X : Op (Fin d × Fin d)) :
    Op (Fin d × Fin d) :=
  fun p q => ∫ U : UGrp (Bits n),
    ((resLow d (U : QOp n) ⊗ₖ resLow d (U : QOp n))ᴴ * X *
      (resLow d (U : QOp n) ⊗ₖ resLow d (U : QOp n))) p q ∂D

/-- **Definition 3.13** (p. 19) for `S = span{|x⟩ : x ∉ [d]}`: a distribution `𝔇` over `n`-qubit
unitaries is an **`S`-preserving `ε`-approximate `O`-restricted unitary 2-design** if (almost)
every `U ∼ 𝔇` decomposes as `U = 1_S ⊕ U_{S^⊥}` (it fixes every `|x⟩`, `x ∉ [d]`) and the restricted
distribution `𝔇|_{S^⊥}` of `U_{S^⊥}` is an `ε`-approximate `O`-restricted 2-design over
`U(S^⊥) ≅ U(d)` (both (3) and (4), against the Haar measure `μ^Haar_d`). -/
def IsSPresApproxRestricted2Design (n d : ℕ) (D : Measure (UGrp (Bits n)))
    (O : Op (Fin d × Fin d)) (ε : ℝ) : Prop :=
  (∀ᵐ U ∂D, IsCoordUnitary (lowCoords n d) U) ∧
    opNorm (twirlFwdRes d D O - twirlFwd (haarU (Fin d)) O) ≤ ε ∧
    opNorm (twirlInvRes d D O - twirlInv (haarU (Fin d)) O) ≤ ε

/-! ## The ensemble `𝔇_3fold` (Definition 3.14, p. 20) -/

/-- The `n`-qubit phase operator `Z_f` of `f : [d] → [d]`: `|x⟩ ↦ ω_d^{f(x)} |x⟩` for `x ∈ [d]`,
`|x⟩ ↦ |x⟩` otherwise (`ω_d = e^{2π i/d}`). -/
def zPhase (n d : ℕ) (f : Fin d → Fin d) : QOp n :=
  Matrix.diagonal fun x =>
    if h : bval x < d then Complex.exp (2 * Real.pi * Complex.I * ((f ⟨bval x, h⟩ : ℕ) : ℂ) / d)
    else 1

/-- The `n`-qubit Fourier transform `H_d`: `|x⟩ ↦ d^{-1/2} Σ_{y∈[d]} ω_d^{xy} |y⟩` for `x ∈ [d]`,
`|x⟩ ↦ |x⟩` otherwise. -/
def hFourier (n d : ℕ) : QOp n :=
  fun y x =>
    if bval x < d ∧ bval y < d then
      Complex.exp (2 * Real.pi * Complex.I * ((bval x * bval y : ℕ) : ℂ) / d) / Real.sqrt d
    else if y = x then 1 else 0

/-- A matrix as an element of the unitary group (the identity if it is not unitary; never used
for the unitary matrices `Z_f`, `H_d` and their products). -/
def toU {ι : Type} [Fintype ι] [DecidableEq ι] (M : Op ι) : UGrp ι :=
  haveI := Classical.propDecidable (M ∈ Matrix.unitaryGroup ι ℂ)
  if h : M ∈ Matrix.unitaryGroup ι ℂ then ⟨M, h⟩ else 1

/-- The unitary `Z_{f₃} H_d Z_{f₂} H_d Z_{f₁}`. -/
def threeFold (n d : ℕ) (f : (Fin d → Fin d) × (Fin d → Fin d) × (Fin d → Fin d)) : QOp n :=
  zPhase n d f.2.2 * hFourier n d * zPhase n d f.2.1 * hFourier n d * zPhase n d f.1

/-- **Definition 3.14** (p. 20): `𝔇_3fold`, the uniform distribution of
`Z_{f₃} H_d Z_{f₂} H_d Z_{f₁}` over independent uniformly random `f₁, f₂, f₃ : [d] → [d]`. -/
def D3fold (n d : ℕ) : Measure (UGrp (Bits n)) :=
  ((Fintype.card ((Fin d → Fin d) × (Fin d → Fin d) × (Fin d → Fin d)) : ENNReal)⁻¹) •
    ∑ f : (Fin d → Fin d) × (Fin d → Fin d) × (Fin d → Fin d), Measure.dirac (toU (threeFold n d f))

/-! ## Subspace-preserving strong PRU (Definition 3.2, p. 13) -/

/-- A keyed family of `n`-qubit operators `{spsPRU_k}_{k ∈ K}`, keys `K = {0,1}^{κ(n)}`, with
circuits for every key. -/
structure SPSPRU where
  /-- key length -/
  κ : ℕ → ℕ
  /-- `spsPRU_k` -/
  U : (n : ℕ) → Bits (κ n) → QOp n
  /-- the circuit implementing `spsPRU_k` -/
  circ : (n : ℕ) → Bits (κ n) → Prog 0 noPorts n n

/-- The classical input of the circuit generator: `(1^n, d(n), k)`. -/
def spsInput (d : ℕ → ℕ) (κ : ℕ → ℕ) (a : Σ n, Bits (κ n)) : Str :=
  pairS (unary a.1) (pairS (encBin (d a.1)) (toStr a.2))

/-- **Definition 3.2** (p. 13) for `S = span{|x⟩ : x ∈ {0,1}^n ∖ [d(n)]}`: an **`S`-preserving
strong pseudorandom unitary**. The keyed family consists of unitaries with polynomial key length,
and
* **Efficiency**: a uniform polynomial-time machine, given `(1^n, d(n), k)`, outputs a quantum circuit
  implementing `spsPRU_k` up to diamond error `2^{−n}`;
* **`S`-preserving**: `spsPRU_k |x⟩ = |x⟩` for every key and every `x ∉ [d]` (hence on all of `S`);
* **Pseudorandomness**: every polynomial-size binary-output adversary with forward and inverse
  queries in any order has negligible advantage in distinguishing `spsPRU_k` (uniform key) from
  `U ∼ μ^Haar_{S^⊥}`. -/
def IsSPSPRU (d : ℕ → ℕ) (P : SPSPRU) : Prop :=
  PolyBounded P.κ ∧
  (∀ n key, P.U n key ∈ Matrix.unitaryGroup (Bits n) ℂ) ∧
  UniformQPT (spsInput d P.κ) (fun a => P.circ a.1 a.2) ∧
  (∀ n key, diamondDist ((P.circ n key).chan (noOracle 0)) (conjBy (P.U n key)) ≤
    (2 : ℝ) ^ (-(n : ℤ))) ∧
  (∀ n key (x : Bits n), ¬ bval x < d n → P.U n key *ᵥ ket x = ket x) ∧
  ∀ A : (n : ℕ) → Prog 1 (fun _ => n) 0 1, PolySize A →
    ∃ ν, Negligible ν ∧ ∀ n,
      |avg (fun key : Bits (P.κ n) => probOne ((A n).chan (fun _ => uPort (P.U n key)) 1)) -
        ∫ V : UGrp (Bits n), probOne ((A n).chan (fun _ => uPort (V : QOp n)) 1)
          ∂(haarOn (lowCoords n (d n)))| ≤ ν n

/-- A **strong pseudorandom unitary** ([MH25], Theorem 3.1, p. 13): the case `S = {0}`, i.e.
`d(n) = 2^n` (p. 14: "the strong PRU considered in [MH25] is equivalent to the special case …
`S = span ∅ = {0}`"). -/
def IsStrongPRU (P : SPSPRU) : Prop := IsSPSPRU (fun n => 2 ^ n) P

/-- `d = n^{ω(1)}`: for every `c`, `d(n) ≥ n^c` for all sufficiently large `n`. -/
def SuperPoly (d : ℕ → ℕ) : Prop := ∀ c : ℕ, ∀ᶠ n in Filter.atTop, n ^ c ≤ d n

end ObfArbQC


