-- Prove2me | Definitions.hex_6e.hex_12.Def_QDriftConc_Basic
-- name    : QDriftConc_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:05.772526+00:00
-- url     : https://prove2.me/theorems/6e12f821-4306-562a-8552-15f722f7ab4a
-- title:
--   Operators, unit vectors, unitary channels, the worst-case and fixed-input errors, and random matrices (expectation, average channel, $\mathbb E_{k-1}$)
-- statement:
--   Vectors of $\mathbb C^d$ are functions $\mathrm{Fin}\,d\to\mathbb C$ with the Euclidean norm $\|\psi\|_{\ell_2}=(\sum_i|\psi_i|^2)^{1/2}$; a **unit vector** has norm 1 (a pure state $|\psi\rangle$). Operators are $d\times d$ complex matrices; $\|\cdot\|$ is the operator norm, $\|\cdot\|_1$ the trace norm and $\|\cdot\|_\diamond$ the unnormalized diamond norm (published `QDriftCompiler` and `QAlgorithms` definitions).
--
--   * $\langle O\rangle_{|\phi\rangle}=\langle\phi|O|\phi\rangle$; $|\psi\rangle\langle\psi|$ = `pureState ψ`; a matrix $U$ is **unitary** if $U^\dagger U=UU^\dagger=I$; the **unitary channel** is $\mathcal U(X)=UXU^\dagger$; $e^{-itH}$ = `hamEvol H t` (matrix exponential).
--   * $A_N\cdots A_1$ = `prodRev A` (the first factor acts first) and $\Phi_N\circ\cdots\circ\Phi_1$ = `compRev Φ`.
--   * **Observable distance** $\mathrm{obsDist}(u,v)=\sup_{\|O\|\le1}|\langle O\rangle_u-\langle O\rangle_v|$ and its Hermitian version $\sup_{O=O^\dagger,\|O\|\le1}$ (Theorem 2).
--   * **Worst-case error** (p. 4): $\mathrm{worstErr}(A,B)=\sup_{|\psi\rangle}\sup_{\|O\|\le1}|\langle O\rangle_{A|\psi\rangle}-\langle O\rangle_{B|\psi\rangle}|$.
--   * For a random matrix $A$ on a probability space: $\mathbb EA$ entrywise; the **average channel** $(\mathbb E\mathcal V)(X)=\mathbb E[VXV^\dagger]$; the conditional expectation $\mathbb E[A\mid m]$ entrywise; $\sigma(V_1,\dots,V_{k-1})$ and $\mathbb E_{k-1}V_k=\mathbb E[V_k\mid V_{k-1},\dots,V_1]$ (Eq. (9)).
--
--   **Formalization Note** Suprema are taken in $[0,\infty]$, so they are true suprema (no real `sSup` default). The average channel is defined on the matrix units, $(\mathbb E\mathcal V)(X)=\sum_{ij}X_{ij}\,\mathbb E[VE_{ij}V^\dagger]$, which is linear by construction and equals $\mathbb E[VXV^\dagger]$ for bounded (unitary) $V$. Random matrices carry the Borel σ-algebra of their entries (a scoped instance). Index $k=0$ of a sequence is the paper's $k=1$.
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, p. 4 (diamond distance of two unitaries and its observable form), p. 6 (Eqs. (8)–(9)), p. 10 (Eq. (18)), p. 16 (Lemma 3.4)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory

noncomputable section

namespace QDriftConc

/-!
# Operators, states, unitary channels, error measures and random matrices

Chen, Huang, Kueng, Tropp, *Concentration for random product formulas*, arXiv:2008.11751v4:
p. 4 (the diamond distance of two unitaries and its observable form), p. 6 (Eqs. (8)–(9):
random products, `E_{k−1}`), p. 10 (Eq. (18): the diamond norm), p. 14 (Eqs. (B2)–(B3):
martingales), p. 16 (Lemma 3.4: unitary channels and their averages).

Operators on `ℂ^d` are `d × d` complex matrices (`QDriftCompiler.Op d`), superoperators are
`ℂ`-linear maps of operators (`QDriftCompiler.SuperOp d`). The published definitions supply
the operator norm `QDriftCompiler.opNorm` (largest singular value), the trace norm
`QAlgorithms.traceNorm` (`‖Y‖₁ = Tr √(Y†Y)`, no factor `½`), the unnormalized diamond norm
`QDriftCompiler.diamondNorm` (`‖Φ‖⋄ = sup_{‖X‖₁ = 1} ‖(Φ ⊗ id)(X)‖₁`, valued in `ℝ≥0∞`, an
ancilla as large as the system), the superoperator `X ↦ A X B` (`QDriftCompiler.conjMap`) and
density operators (`QDriftCompiler.IsDensity`). Vectors of `ℂ^d` are functions `Fin d → ℂ`.
-/

open QDriftCompiler

variable {d : ℕ}

/-- The Euclidean norm `‖ψ‖_{ℓ2} = (Σ_i |ψ_i|²)^{1/2}` of a vector of `ℂ^d`. -/
def vnorm (ψ : Fin d → ℂ) : ℝ := Real.sqrt (∑ i, ‖ψ i‖ ^ 2)

/-- `ψ` is a unit vector (a pure state `|ψ⟩`). -/
def IsUnitVec (ψ : Fin d → ℂ) : Prop := vnorm ψ = 1

/-- `U` is unitary: `U†U = UU† = I`. -/
def IsUnitary (U : Op d) : Prop := U ∈ Matrix.unitaryGroup (Fin d) ℂ

/-- The expectation value `⟨O⟩_{|φ⟩} = ⟨φ| O |φ⟩` (p. 4). -/
def expVal (O : Op d) (φ : Fin d → ℂ) : ℂ := star φ ⬝ᵥ (O *ᵥ φ)

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def pureState (ψ : Fin d → ℂ) : Op d := Matrix.vecMulVec ψ (star ψ)

/-- The unitary channel `𝒰(X) = U X U†`. -/
def unitaryChannel (U : Op d) : SuperOp d := conjMap U Uᴴ

/-- The time evolution `exp(−i t H)` (matrix exponential). -/
def hamEvol (H : Op d) (t : ℝ) : Op d := NormedSpace.exp ((-((t : ℂ) * Complex.I)) • H)

/-- The ordered product `A_N ⋯ A_1` of `N` matrices (`A 0` acts first: in Lean the factors are
`A ⟨N−1⟩ * ⋯ * A ⟨0⟩`; the empty product is `I`). -/
def prodRev {N : ℕ} (A : Fin N → Op d) : Op d := (List.ofFn fun k : Fin N => A k.rev).prod

/-- The ordered composition `Φ_N ∘ ⋯ ∘ Φ_1` of `N` superoperators (`Φ 0` acts first). -/
def compRev {N : ℕ} (Φ : Fin N → SuperOp d) : SuperOp d :=
  (List.ofFn fun k : Fin N => Φ k.rev).prod

/-- The largest observable deviation between two vectors over all operators `O` with
`‖O‖ ≤ 1`: `sup_{‖O‖ ≤ 1} |⟨O⟩_{u} − ⟨O⟩_{v}|`, valued in `ℝ≥0∞` (a true supremum). -/
def obsDist (u v : Fin d → ℂ) : ℝ≥0∞ :=
  ⨆ O : {O : Op d // opNorm O ≤ 1}, ENNReal.ofReal ‖expVal O.1 u - expVal O.1 v‖

/-- The same supremum over Hermitian `O` only (`O† = O`, `‖O‖ ≤ 1`), as in Theorem 2. -/
def obsDistHerm (u v : Fin d → ℂ) : ℝ≥0∞ :=
  ⨆ O : {O : Op d // O.IsHermitian ∧ opNorm O ≤ 1}, ENNReal.ofReal ‖expVal O.1 u - expVal O.1 v‖

/-- The worst-case error of Theorem 1 between two operators (p. 4):
`max_{|ψ⟩ state} max_{‖O‖ ≤ 1} |⟨O⟩_{A|ψ⟩} − ⟨O⟩_{B|ψ⟩}|`, valued in `ℝ≥0∞`. -/
def worstErr (A B : Op d) : ℝ≥0∞ :=
  ⨆ ψ : {ψ : Fin d → ℂ // IsUnitVec ψ}, obsDist (A *ᵥ ψ.1) (B *ᵥ ψ.1)

/-! ### Random matrices -/

/-- Random matrices carry the Borel σ-algebra of their entries (`Op d` is `Fin d → Fin d → ℂ`);
in finite dimension it is the Borel σ-algebra of every matrix norm. -/
scoped instance instMeasurableSpaceOp : MeasurableSpace (Op d) :=
  (inferInstance : MeasurableSpace (Fin d → Fin d → ℂ))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The expectation `E[A]` of a random matrix, entry by entry: `(E A)_{ij} = ∫ A_{ij} dμ`. -/
def expectMat (μ : Measure Ω) (A : Ω → Op d) : Op d :=
  Matrix.of fun i j => ∫ ω, A ω i j ∂μ

/-- The average channel `(E𝒱)(X) = E[V X V†]` of a random matrix `V`. It is defined on the matrix
units, `(E𝒱)(X) = Σ_{ij} X_{ij} E[V E_{ij} V†]`, which makes it `ℂ`-linear by construction; it
equals `E[V X V†]` (entrywise integral) whenever the entries of `V` are bounded, e.g. `V`
unitary. -/
def avgChannel (μ : Measure Ω) (V : Ω → Op d) : SuperOp d where
  toFun X := ∑ i, ∑ j, X i j • expectMat μ (fun ω => V ω * Matrix.single i j 1 * (V ω)ᴴ)
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.smul_sum, smul_smul]

/-- The conditional expectation `E[A | m]` of a random matrix given a σ-algebra `m`, entry by
entry. -/
def condExpMat {Ω : Type*} [mΩ : MeasurableSpace Ω] (m : MeasurableSpace Ω)
    (μ : @Measure Ω mΩ) (A : Ω → Op d) : Ω → Op d :=
  fun ω => Matrix.of fun i j => (μ[fun ω' => A ω' i j | m]) ω

/-- The σ-algebra `σ(V_1, …, V_{k−1})` generated by the steps before step `k` of a random
sequence `V : Fin N → Ω → Op d` (`V 0` is the paper's `V_1`; for the first step it is the
trivial σ-algebra). -/
@[instance_reducible] def pastSigma {N : ℕ} (V : Fin N → Ω → Op d) (k : Fin N) : MeasurableSpace Ω :=
  ⨆ (i : Fin N) (_ : i < k), MeasurableSpace.comap (V i) inferInstance

/-- `E_{k−1} V_k := E[V_k | V_{k−1}, …, V_1]` (Eq. (9)), entrywise. -/
def condExpPast (μ : Measure Ω) {N : ℕ} (V : Fin N → Ω → Op d) (k : Fin N) : Ω → Op d :=
  condExpMat (pastSigma V k) μ (V k)

end QDriftConc


