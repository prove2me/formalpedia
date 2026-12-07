-- Prove2me | Definitions.hex_ee.hex_1a.Def_ObfArbQC_Ext_Defs
-- name    : ObfArbQC_Ext_Defs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:17.996478+00:00
-- url     : https://prove2.me/theorems/ee1a9241-a872-5049-a6fa-f796dec1b204
-- title:
--   Circuits with parameter p, Q_arbitrary, Q_unitary, unitary extensions U(2^m)|_Φ and μ^unif_Φ (Definitions 4.1, 4.2, 4.7)
-- statement:
--   1. **Definition 4.1.** A quantum circuit with parameter $p=(n,n',m,s)$ initializes $m-n$ ancilla qubits to $|1\rangle$, takes an $n$-qubit input on the last $n$ qubits, applies $s$ unitary gates and outputs the last $n'$ qubits. $U_Q$ is the product of its gates and $\Gamma_Q(\rho)=\mathrm{Tr}_{[:-n']}[U_Q(1^{m-n}\otimes\rho)U_Q^\dagger]$ the quantum map it implements; one may assume $m\ge n+2n'$.
--   2. **Definition 4.2.** $\mathcal Q_{\mathsf{arbitrary}}$ consists of the families $Q=(Q_\lambda)_\lambda$ of circuits of $\mathrm{poly}(\lambda)$ width and size; $\mathcal Q_{\mathsf{unitary}}$ of those whose maps are negligibly close in diamond distance to unitary transformations $U_\lambda$. A family $Q$ **implements** maps $\Phi_\lambda$ up to negligible error if $\|Q_\lambda(\cdot)-\Phi_\lambda(\cdot)\|_\diamond\le\mathsf{negl}(\lambda)$.
--   3. **Definition 4.7.** For $\Phi:\mathcal D_n\to\mathcal D_{n'}$ and $m\ge n+2n'$, the set of unitary extensions is
--   $$\mathcal U(2^m)|_\Phi=\big\{V\in\mathcal U(2^m):\mathrm{Tr}_{[:-n']}V(1^{m-n}\otimes\cdot)V^\dagger=\Phi(\cdot)\big\},$$
--   with the topology induced from $\mathcal U(2^m)$.
--   4. **$\mu^{\mathsf{unif}}_\Phi(2^m)$** is the law of $(U\otimes I_{n'})VU'$ for $U\sim\mu^{\mathsf{Haar}}_{2^{m-n'}}$, $U'\sim\mu^{\mathsf{Haar}}_{\mathrm{span}\{|x\rangle\}_{x\in[2^m-2^n]}}$ independent and a fixed $V\in\mathcal U(2^m)|_\Phi$ (Remark 2). Here $[2^m-2^n]$ is the set of $m$-bit strings whose first $m-n$ bits are not all $1$. The invariance property of Lemma 4.9 is recorded as a predicate on measures on $\mathcal U(2^m)|_\Phi$.
--
--   **Formalization Note** Gates are Clifford+T. The width is written $m=r+n'$ so that $U\otimes I_{n'}$ is typed. The paper defines $\mu^{\mathsf{unif}}_\Phi$ as the unique invariant measure of Lemma 4.9; Lemma 4.9 as stated in this mission identifies it with the sampling procedure used here, and Remark 2 shows the choice of $V$ is immaterial. If $\mathcal U(2^m)|_\Phi$ were empty the measure would be $0$; by Lemma 4.8 it is nonempty for every quantum map with $m\ge n+2n'$.
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Definitions 4.1, 4.2, p. 25; Definition 4.7, p. 29; Lemma 4.9 and Remark 2, pp. 30-32 (PDF 25, 29-32)

import Mathlib
import Definitions.hex_84.hex_9d.Def_ObfArbQC_Prelim_Compute

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-! # Circuits with a parameter, circuit classes, unitary extensions (Sections 4, 4.2)

Huang, Tang, arXiv:2601.08969v2, Definitions 4.1, 4.2 (p. 25), Definition 4.7 (p. 29),
Lemma 4.9 and Remark 2 (pp. 30-32). -/

/-- **Definition 4.1** (p. 25): a quantum circuit with parameter `p = (n, n', m, s)`: it
initializes `m − n` ancilla qubits to `|1⟩`, takes an `n`-qubit input on the last `n` qubits,
applies `s` unitary gates (Clifford+T) on its `m` qubits and outputs the last `n'` qubits. -/
structure PCirc where
  /-- input length -/
  n : ℕ
  /-- output length -/
  n' : ℕ
  /-- width -/
  m : ℕ
  /-- the gates, applied in order -/
  gates : List (Instr m)

/-- A circuit parameter `p = (n, n', m, s)`. -/
structure Param where
  n : ℕ
  n' : ℕ
  m : ℕ
  s : ℕ

/-- The parameter of a circuit (`s` is the number of gates). -/
def PCirc.param (Q : PCirc) : Param := ⟨Q.n, Q.n', Q.m, Q.gates.length⟩

/-- `U_Q`: the product of the gates of `Q`, the first gate rightmost. -/
def PCirc.U (Q : PCirc) : QOp Q.m := Q.gates.foldl (fun M g => gateMat g * M) 1

/-- `Γ_Q = Tr_{[:-n']}[U_Q (1^{m−n} ⊗ ·) U_Q†]`, the quantum map implemented by `Q` (p. 25). -/
def PCirc.Γ (Q : PCirc) : Superop (Bits Q.n) (Bits Q.n') := extMap Q.m Q.n Q.n' Q.U

/-- The code of a circuit. -/
def PCirc.enc (Q : PCirc) : Str :=
  encNat Q.n ++ encNat Q.n' ++ encNat Q.m ++ encStr (Q.gates.map encInstr)

/-- The code of `(1^λ, 1^p)`. -/
def paramStr (lam : ℕ) (p : Param) : Str :=
  encNat lam ++ encNat p.n ++ encNat p.n' ++ encNat p.m ++ encNat p.s

/-- **Definition 4.2** (p. 25): `Q_arbitrary`, the families `Q = (Q_λ)_λ` of circuits of
`poly(λ)` width and `poly(λ)` size, with the convention `m ≥ n + 2n'` of Definition 4.1 ("We can
assume without loss of generality that `m ≥ n + 2n'`"). -/
def IsQArb (Q : ℕ → PCirc) : Prop :=
  (∀ lam, (Q lam).n + 2 * (Q lam).n' ≤ (Q lam).m) ∧
    PolyBounded (fun lam => (Q lam).m) ∧ PolyBounded (fun lam => (Q lam).gates.length)

/-- A family `Q` **implements** the family of maps `Φ` up to negligible error:
`‖Q_λ(·) − Φ_λ(·)‖_⋄ ≤ negl(λ)` (Definition 4.5, p. 27). -/
def ImplNegl (Q : ℕ → PCirc) (Φ : (lam : ℕ) → Superop (Bits (Q lam).n) (Bits (Q lam).n')) : Prop :=
  ∃ ν, Negligible ν ∧ ∀ lam, diamondDist (Q lam).Γ (Φ lam) ≤ ν lam

/-- Reading `n'` bits as `n` bits (truncating or padding with `0`; the identity when `n = n'`). -/
def castB {n n' : ℕ} (y : Bits n') : Bits n := fun j => if h : (j : ℕ) < n' then y ⟨j, h⟩ else false

/-- A map `D_n → D_{n'}` read as a map between registers of other sizes (the identity relabeling
when the sizes agree). -/
def castSup {n n' a b : ℕ} (Φ : Superop (Bits n) (Bits n')) : Superop (Bits a) (Bits b) :=
  fun ρ y y' => Φ (fun u u' => ρ (castB u) (castB u')) (castB y) (castB y')

/-- `Φ` is a unitary transformation `ρ ↦ U ρ U†` (with `n = n'`). -/
def IsUnitaryChannel {n n' : ℕ} (Φ : Superop (Bits n) (Bits n')) : Prop :=
  n = n' ∧ ∃ U ∈ Matrix.unitaryGroup (Bits n) ℂ, ∀ ρ, Φ ρ = castSup (conjBy U) ρ

/-- **Definition 4.2** (p. 25): `Q_unitary`, the families in `Q_arbitrary` (with `n = n'`) that are
negligibly close in diamond distance to a unitary transformation `U_λ`. -/
def IsQUnitary (Q : ℕ → PCirc) : Prop :=
  IsQArb Q ∧ (∀ lam, (Q lam).n = (Q lam).n') ∧
    ∃ Φ : (lam : ℕ) → Superop (Bits (Q lam).n) (Bits (Q lam).n'),
      (∀ lam, IsUnitaryChannel (Φ lam)) ∧ ImplNegl Q Φ

/-! ## Unitary extensions and `μ^unif_Φ` (Section 4.2) -/

/-- **Definition 4.7** (p. 29): the set `U(2^m)|_Φ` of `m`-qubit unitary extensions of
`Φ : D_n → D_{n'}`, for `m = r + n'`:
`{V ∈ U(2^m) : Tr_{[:-n']} V(1^{m−n} ⊗ ·)V† = Φ(·)}`. It carries the subspace topology of `U(2^m)`.

**Formalization Note** The width is written `m = r + n'` so that `U ⊗ I_{n'}` for `U ∈ U(2^{m−n'})`
is typed; Definition 4.7 requires `m ≥ n + 2n'`, i.e. `r ≥ n + n'`, assumed where it is used. The
two maps are compared on all operators (both are linear). -/
def extSet (r n n' : ℕ) (Φ : Superop (Bits n) (Bits n')) : Set (UGrp (Bits (r + n'))) :=
  {V | ∀ ρ, extMap (r + n') n n' (V : QOp (r + n')) ρ = Φ ρ}

/-- `[2^m − 2^n]` inside `{0,1}^m`: the strings whose first `m − n` bits are not all `1`
(`span{|x⟩}_{x ∈ [2^m − 2^n]}` is the subspace on which right multiplications act). -/
def ancT (m n : ℕ) : Set (Bits m) := lowCoords m (2 ^ m - 2 ^ n)

instance (m n : ℕ) : DecidablePred (· ∈ ancT m n) := fun x =>
  inferInstanceAs (Decidable (bval x < 2 ^ m - 2 ^ n))

/-- `f_V(U, U') = (U ⊗ I_{n'}) V U'` (proof of Lemma 4.9, p. 30). -/
def fV {r n' : ℕ} (V : UGrp (Bits (r + n'))) (p : UGrp (Bits r) × UGrp (Bits (r + n'))) :
    UGrp (Bits (r + n')) :=
  kronIdU n' p.1 * V * p.2

theorem kronIdU_continuous (a b : ℕ) : Continuous (kronIdU (a := a) b) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [kronBits, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  have h : Continuous fun U : UGrp (Bits a) => (U : QOp a) :=  continuous_subtype_val
  exact ((continuous_apply_apply _ _).comp h).mul continuous_const

theorem fV_continuous {r n' : ℕ} (V : UGrp (Bits (r + n'))) : Continuous (fV V) := by
  unfold fV
  exact (((kronIdU_continuous r n').comp continuous_fst).mul continuous_const).mul continuous_snd

/-- **`μ^unif_Φ(2^m)`** (Lemma 4.9 and Remark 2, pp. 30-32), on `U(2^m)` with `m = r + n'`: the law
of `(U ⊗ I_{n'}) V U'` for `U ∼ μ^Haar_{2^{m−n'}}`, `U' ∼ μ^Haar_{span{|x⟩}_{x∈[2^m−2^n]}}` independent
and a fixed `V ∈ U(2^m)|_Φ` (`0` if there is none).

**Formalization Note** The paper defines `μ^unif_Φ` as the unique invariant probability measure of
Lemma 4.9 and identifies it with its pushforward to `U(2^m)`; Lemma 4.9 (as stated in this mission)
identifies that measure with this one, and Remark 2 shows the choice of `V` is immaterial. -/
def muUnif (r n n' : ℕ) (Φ : Superop (Bits n) (Bits n')) : Measure (UGrp (Bits (r + n'))) :=
  haveI := Classical.propDecidable (extSet r n n' Φ).Nonempty
  if h : (extSet r n n' Φ).Nonempty then
    ((haarU (Bits r)).prod (haarOn (ancT (r + n') n))).map (fV h.some)
  else 0

/-- Left translate `(U ⊗ I_{n'}) A` of a set `A ⊆ U(2^m)|_Φ`. -/
def leftTr {r n n' : ℕ} {Φ : Superop (Bits n) (Bits n')} (U : UGrp (Bits r))
    (A : Set (extSet r n n' Φ)) : Set (extSet r n n' Φ) :=
  {W | ∃ V ∈ A, (W : UGrp (Bits (r + n'))) = kronIdU n' U * V}

/-- Right translate `A U'` of a set `A ⊆ U(2^m)|_Φ`. -/
def rightTr {r n n' : ℕ} {Φ : Superop (Bits n) (Bits n')} (U' : UGrp (Bits (r + n')))
    (A : Set (extSet r n n' Φ)) : Set (extSet r n n' Φ) :=
  {W | ∃ V ∈ A, (W : UGrp (Bits (r + n'))) = (V : UGrp (Bits (r + n'))) * U'}

/-- The defining property of `μ^unif_Φ` in **Lemma 4.9** (p. 30): a probability measure on the Borel
sets of `U(2^m)|_Φ` (subspace topology) with `μ((U ⊗ I_{n'})A) = μ(A U') = μ(A)` for every Borel
`A ⊆ U(2^m)|_Φ`, every `U ∈ U(2^{m−n'})` and every `U' ∈ U(span{|x⟩}_{x ∈ [2^m − 2^n]})`. -/
def IsUnifExt {r n n' : ℕ} {Φ : Superop (Bits n) (Bits n')} (μ : Measure (extSet r n n' Φ)) :
    Prop :=
  IsProbabilityMeasure μ ∧
    ∀ A : Set (extSet r n n' Φ), MeasurableSet A → ∀ U : UGrp (Bits r),
      ∀ U' : UGrp (Bits (r + n')), IsCoordUnitary (ancT (r + n') n) U' →
        μ (leftTr U A) = μ A ∧ μ (rightTr U' A) = μ A

end ObfArbQC


