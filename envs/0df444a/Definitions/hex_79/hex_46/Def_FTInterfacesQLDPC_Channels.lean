-- Prove2me | Definitions.hex_79.hex_46.Def_FTInterfacesQLDPC_Channels
-- name    : FTInterfacesQLDPC_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:07.861143+00:00
-- url     : https://prove2.me/theorems/7946ee36-dd15-5d24-b98f-629e8084c6c0
-- title:
--   Quantum channels on qubit registers, weight, local stochastic channels, diamond norm
-- statement:
--   The channel layer of the mission.
--
--   **Registers and channels.** Qubits are labelled by a finite set $Q$; the computational basis of the register is $\{0,1\}^Q$ and operators are complex matrices indexed by basis strings. A superoperator $\mathcal T:L(\mathbb C^{\alpha})\to L(\mathbb C^{\beta})$ is a map on matrices; it is a *quantum channel* if $\mathcal T(\rho)=\sum_i K_i\rho K_i^\dagger$ for finitely many Kraus operators with $\sum_i K_i^\dagger K_i=\mathbb 1$. Tensor products $\mathcal T_1\otimes\mathcal T_2$ and $\bigotimes_i\mathcal T_i$ are defined through the matrix-unit expansion of the input, so they apply to inputs entangled with any further system; $\mathcal T\otimes\mathcal I[R]$ acts as the identity on a finite reference system $R$.
--
--   **Weight (Definitions 3–4).** An operator $E$ on $Q\otimes R$ has weight at most $z$ with respect to a set $S\subseteq Q$ of qubits if it is a linear combination of operators of the form $\mathbb 1[S\setminus A]\otimes E'$ with $A\subseteq S$ and $|A|\le z$ (all other qubits and $R$ are part of the reference). A channel has weight at most $z$ if some Kraus representation consists of such operators.
--
--   **Local stochastic channels (Definitions 15–16).** Let the qubits $Q$ be partitioned into blocks $B_1,\dots,B_h$. A channel $\mathcal W$ on $Q\otimes R$ is local stochastic with parameters $\delta_1,\dots,\delta_h$ if
--   $$\mathcal W=\sum_{A\subseteq Q}\Pr\nolimits_{\mathcal W}(A)\,\mathcal I[Q\setminus A]\otimes\mathcal N_A[A,R]$$
--   for a probability distribution $\Pr_{\mathcal W}$ and channels $\mathcal N_A$, such that $\Pr_{\mathcal W}(T\subseteq A)\le\delta_i^{|T|}$ for every block $i$ and every $T\subseteq B_i$. With one block this is Definition 15.
--
--   **Diamond norm (Definition 5).** $\|\mathcal T\|_\diamond=\sup_G\sup_{\|\rho\|_1\le1}\|(\mathcal T\otimes\mathcal I_G)(\rho)\|_1$, the supremum over all finite reference systems $G$, with $\|X\|_1$ the trace norm. Also $h_2(x)=-x\log_2x-(1-x)\log_2(1-x)$, the binary entropy.
--
--   These notions express every noise statement of the paper: the interfaces turn low-weight noise into local stochastic noise on the output.
--
--   **Formalization Note** A subset $A$ of all qubits encodes the tuple $(A_1,\dots,A_h)$ of Definition 16 via $A_i=A\cap B_i$. The weight bound $z$ is real, as in the paper's uses ($\mu n_i$). The reference is placed after the system in all products.
-- source:
--   arXiv:2602.16948v2, Definitions 3-5, pp. 7-8; Definitions 15-16, pp. 14-15; Lemma 18 (binary entropy), p. 16

import Mathlib

/-!
# Quantum channels on qubit registers, weight, local stochastic channels, diamond norm

Christandl, Fawzi, Goswami, *Fault-tolerant interfaces for quantum LDPC codes*,
arXiv:2602.16948v2, Section 2 (pp. 7–8, 14–15): Definition 3 (weight of an operator),
Definition 4 (weight of a channel), Definition 5 (diamond norm), Definitions 15–16 (local
stochastic channels).

Conventions.
* A register of qubits labelled by a finite type `Q` has computational basis `Q → ZMod 2`
  (`Qb Q`); operators are complex matrices indexed by basis strings.
* A superoperator `Chan α β` is a plain function on matrices. `IsChannel` asks for a finite
  normalized Kraus family (completely positive and trace preserving). Equality of superoperators
  is equality on every operator, so it covers inputs entangled with any further system.
* A reference system `R` is a finite type indexing an orthonormal basis; `T ⊗ I[R]` is
  `tensorChan T id`.
-/

namespace FTInterfacesQLDPC

open Matrix
open scoped ComplexOrder

/-- Computational basis strings of the qubits labelled by `Q`. -/
abbrev Qb (Q : Type) := Q → ZMod 2

/-- A superoperator from operators on the space indexed by `α` to operators on the space indexed
by `β`. -/
abbrev Chan (α β : Type) := Matrix α α ℂ → Matrix β β ℂ

/-- The map `ρ ↦ Σᵢ Kᵢ ρ Kᵢ†` of a finite family of Kraus operators. -/
def krausMap {α β : Type} [Fintype α] {k : ℕ} (K : Fin k → Matrix β α ℂ) : Chan α β :=
  fun ρ => ∑ i, K i * ρ * (K i)ᴴ

/-- A finite Kraus family is normalized: `Σᵢ Kᵢ† Kᵢ = 1`. -/
def IsKrausNormalized {α β : Type} [Fintype β] [DecidableEq α] {k : ℕ}
    (K : Fin k → Matrix β α ℂ) : Prop :=
  ∑ i, (K i)ᴴ * K i = 1

/-- A quantum channel (CPTP map): a superoperator with a finite normalized Kraus family. -/
def IsChannel {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (T : Chan α β) : Prop :=
  ∃ (k : ℕ) (K : Fin k → Matrix β α ℂ), IsKrausNormalized K ∧ T = krausMap K

/-- A density operator: positive semidefinite of unit trace. -/
def IsDensity {α : Type} [Fintype α] (ρ : Matrix α α ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Relabelling of the basis along an equivalence (a unitary channel). -/
def reindexChan {α β : Type} (e : α ≃ β) : Chan α β :=
  fun ρ => ρ.submatrix e.symm e.symm

/-- Tensor product `T₁ ⊗ T₂` of two superoperators, defined on every operator by the matrix-unit
expansion `ρ = Σ ρ_{(a,c),(a',c')} |a⟩⟨a'| ⊗ |c⟩⟨c'|` (so it is the tensor product of linear
maps whenever `T₁, T₂` are linear). -/
def tensorChan {α β γ δ : Type} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (T₁ : Chan α β) (T₂ : Chan γ δ) : Chan (α × γ) (β × δ) :=
  fun ρ => Matrix.of fun p q => ∑ a, ∑ a', ∑ c, ∑ c',
    ρ (a, c) (a', c') * T₁ (Matrix.single a a' 1) p.1 q.1 * T₂ (Matrix.single c c' 1) p.2 q.2

/-- `T ⊗ I[R]`: the superoperator `T` acting on the first factor, the identity on a reference
system `R`. -/
def withRef {α β : Type} [Fintype α] [DecidableEq α] (R : Type) [Fintype R] [DecidableEq R]
    (T : Chan α β) : Chan (α × R) (β × R) :=
  tensorChan T (id : Chan R R)

/-- Tensor product `⊗ᵢ Tᵢ` of a finite family of superoperators, by the matrix-unit expansion. -/
def piChan {ι : Type} [Fintype ι] [DecidableEq ι] {α β : ι → Type} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (T : ∀ i, Chan (α i) (β i)) : Chan (∀ i, α i) (∀ i, β i) :=
  fun ρ => Matrix.of fun b b' => ∑ a, ∑ a', ρ a a' *
    ∏ i, T i (Matrix.single (a i) (a' i) 1) (b i) (b' i)

/-- Partial trace over the second tensor factor. -/
def ptraceRight {α γ : Type} [Fintype γ] : Chan (α × γ) α :=
  fun ρ => Matrix.of fun a a' => ∑ c, ρ (a, c) (a', c)

/-- Mixture `(1 - τ) A + τ B` of two superoperators. -/
def mix {α β : Type} (τ : ℝ) (A B : Chan α β) : Chan α β :=
  fun ρ => ((1 - τ : ℝ) : ℂ) • A ρ + ((τ : ℝ) : ℂ) • B ρ

/-! ### Registers: blocks of qubits -/

/-- Relabelling of qubits along a bijection of labels, with a reference system untouched. -/
def relabel {Q Q' : Type} (R : Type) (e : Q ≃ Q') : Chan (Qb Q × R) (Qb Q' × R) :=
  reindexChan ((Equiv.arrowCongr e (Equiv.refl (ZMod 2))).prodCongr (Equiv.refl R))

/-- `h` (or `|B|`) blocks, each acted on by its own superoperator `T b` from the qubits `I` to the
qubits `O`: the tensor product `⊗_b T b` on the qubits `B × I`. -/
def blocksChan {B I O : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    (T : B → Chan (Qb I) (Qb O)) : Chan (Qb (B × I)) (Qb (B × O)) :=
  reindexChan (Equiv.curry B O (ZMod 2)).symm ∘ piChan (α := fun _ => Qb I) (β := fun _ => Qb O) T ∘
    reindexChan (Equiv.curry B I (ZMod 2))

/-- Two superoperators acting in parallel on the two parts of the qubits `A ⊕ B`. -/
def sumChan {A A' B B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T₁ : Chan (Qb A) (Qb A')) (T₂ : Chan (Qb B) (Qb B')) : Chan (Qb (A ⊕ B)) (Qb (A' ⊕ B')) :=
  reindexChan (Equiv.sumArrowEquivProdArrow A' B' (ZMod 2)).symm ∘ tensorChan T₁ T₂ ∘
    reindexChan (Equiv.sumArrowEquivProdArrow A B (ZMod 2))

/-- Moving the reference system next to the second part of a split register:
`Qb (A ⊕ B) × R ≃ Qb A × (Qb B × R)`. -/
def sumRefEquiv (A B R : Type) : Qb (A ⊕ B) × R ≃ Qb A × (Qb B × R) :=
  ((Equiv.sumArrowEquivProdArrow A B (ZMod 2)).prodCongr (Equiv.refl R)).trans
    (Equiv.prodAssoc _ _ _)

/-- `T ⊗ I[B ⊗ R]`: a superoperator on the part `A` of the qubits `A ⊕ B`, the identity on `B` and
on the reference `R`. -/
def onLeft {A A' B R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R]
    [DecidableEq R] (T : Chan (Qb A) (Qb A')) : Chan (Qb (A ⊕ B) × R) (Qb (A' ⊕ B) × R) :=
  reindexChan (sumRefEquiv A' B R).symm ∘ tensorChan T (id : Chan (Qb B × R) (Qb B × R)) ∘
    reindexChan (sumRefEquiv A B R)

/-- Splitting the qubits `S × I` of a block register into the blocks satisfying `p` and the
others. -/
def splitBlocks {S I : Type} (p : S → Prop) [DecidablePred p] :
    S × I ≃ ({s // p s} × I) ⊕ ({s // ¬ p s} × I) :=
  (Equiv.prodCongr (Equiv.sumCompl p).symm (Equiv.refl I)).trans (Equiv.sumProdDistrib _ _ _)

/-! ### Operators acting trivially on some qubits; weight (Definitions 3–4) -/

/-- The qubits in `A` (with the reference `R`) versus the remaining qubits:
`Qb Q × R ≃ (Qb A × R) × Qb (Q ∖ A)`. -/
def splitIn {Q : Type} [DecidableEq Q] (R : Type) (A : Finset Q) :
    Qb Q × R ≃ (Qb {q // q ∈ A} × R) × Qb {q // q ∉ A} :=
  ((Equiv.piEquivPiSubtypeProd (fun q => q ∈ A) (fun _ => ZMod 2)).prodCongr (Equiv.refl R)).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))

/-- The operator `E` on `Qb Q × R` acts as the identity on the qubits outside `A`:
`E = E'[A, R] ⊗ 1[Q ∖ A]` for some operator `E'` on the qubits `A` and the reference. -/
def ActsWithin {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] (A : Finset Q)
    (E : Matrix (Qb Q × R) (Qb Q × R) ℂ) : Prop :=
  ∃ E' : Matrix (Qb {q // q ∈ A} × R) (Qb {q // q ∈ A} × R) ℂ,
    E.submatrix (splitIn R A).symm (splitIn R A).symm =
      Matrix.kroneckerMap (· * ·) E' (1 : Matrix (Qb {q // q ∉ A}) (Qb {q // q ∉ A}) ℂ)

/-- **Definition 3** (weight of an operator), relative to the qubits `S` (all other qubits being
part of the reference): `E` is a linear combination of operators `1[S ∖ A] ⊗ E'` with `A ⊆ S`,
`|A| ≤ z`. -/
def OpWeightLE {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] (S : Finset Q) (z : ℝ)
    (E : Matrix (Qb Q × R) (Qb Q × R) ℂ) : Prop :=
  E ∈ Submodule.span ℂ
    {E' | ∃ A : Finset Q, A ⊆ S ∧ (A.card : ℝ) ≤ z ∧ ActsWithin ((Finset.univ \ S) ∪ A) E'}

/-- **Definition 4** (weight of a channel), relative to the qubits `S`: some normalized Kraus
representation `N = Σᵢ Eᵢ (·) Eᵢ†` has every `Eᵢ` of weight at most `z` relative to `S`. -/
def ChanWeightLE {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (S : Finset Q) (z : ℝ) (N : Chan (Qb Q × R) (Qb Q × R)) : Prop :=
  ∃ (k : ℕ) (K : Fin k → Matrix (Qb Q × R) (Qb Q × R) ℂ),
    IsKrausNormalized K ∧ N = krausMap K ∧ ∀ i, OpWeightLE S z (K i)

/-! ### Local stochastic channels (Definitions 15–16) -/

/-- `M` is `I[Q ∖ A] ⊗ N[A, R]` for a quantum channel `N` on the qubits `A` and the reference. -/
def IsIdOutside {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (A : Finset Q) (M : Chan (Qb Q × R) (Qb Q × R)) : Prop :=
  ∃ N : Chan (Qb {q // q ∈ A} × R) (Qb {q // q ∈ A} × R), IsChannel N ∧
    M = reindexChan (splitIn R A).symm ∘
      tensorChan N (id : Chan (Qb {q // q ∉ A}) (Qb {q // q ∉ A})) ∘ reindexChan (splitIn R A)

/-- A decomposition witnessing **Definitions 15–16**: the qubits `Q` are partitioned into blocks
`blk q ∈ ι` with parameters `δ i`; `W = Σ_{A ⊆ Q} P(A) · I[Q ∖ A] ⊗ N_A[A, R]` for a probability
distribution `P` on subsets of qubits and channels `N_A`, and for every block `i` and every set
`T` of qubits of block `i`, `Pr(T ⊆ A) = Σ_{A ⊇ T} P(A) ≤ (δ i)^{|T|}`. (A subset `A` of `Q` is
the tuple `(A₁, …, A_h)` of Definition 16, `Aᵢ = A ∩ Bᵢ`.) -/
def IsLSDecomp {Q R ι : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (blk : Q → ι) (δ : ι → ℝ) (W : Chan (Qb Q × R) (Qb Q × R)) (P : Finset Q → ℝ)
    (N : Finset Q → Chan (Qb Q × R) (Qb Q × R)) : Prop :=
  (∀ A, 0 ≤ P A) ∧ ∑ A, P A = 1 ∧ (∀ A, IsIdOutside A (N A)) ∧
    W = (fun ρ => ∑ A, ((P A : ℝ) : ℂ) • N A ρ) ∧
    ∀ (i : ι) (T : Finset Q), (∀ q ∈ T, blk q = i) →
      ∑ A ∈ Finset.univ.filter (fun A => T ⊆ A), P A ≤ δ i ^ T.card

/-- **Definitions 15–16**: `W` is local stochastic with parameters `δ i` with respect to the
blocks `{q | blk q = i}` (Definition 15 is the case of a single block). -/
def IsLocalStochastic {Q R ι : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (blk : Q → ι) (δ : ι → ℝ) (W : Chan (Qb Q × R) (Qb Q × R)) : Prop :=
  ∃ (P : Finset Q → ℝ) (N : Finset Q → Chan (Qb Q × R) (Qb Q × R)), IsLSDecomp blk δ W P N

/-- **Definition 15**: local stochastic with parameter `δ` with respect to all the qubits `Q`. -/
def IsLocalStochastic1 {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (δ : ℝ) (W : Chan (Qb Q × R) (Qb Q × R)) : Prop :=
  IsLocalStochastic (fun _ : Q => ()) (fun _ => δ) W

/-! ### Trace norm and diamond norm (Definition 5) -/

/-- The trace norm `‖X‖₁ = tr √(X† X)`, the sum of the singular values of `X`. -/
noncomputable def traceNorm {α : Type} [Fintype α] [DecidableEq α] (X : Matrix α α ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self X).isHermitian.eigenvalues i)

/-- **Definition 5** (diamond norm): `‖T‖⋄ = sup_G ‖I_G ⊗ T‖₁` with
`‖S‖₁ = sup_{‖ρ‖₁ ≤ 1} ‖S(ρ)‖₁`, the supremum over all finite reference systems `G = ℂ^g`. -/
noncomputable def diamondNorm {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (T : Chan α β) : ℝ :=
  sSup {x : ℝ | ∃ (g : ℕ) (ρ : Matrix (α × Fin g) (α × Fin g) ℂ), traceNorm ρ ≤ 1 ∧
    x = traceNorm (withRef (Fin g) T ρ)}

/-- The binary entropy `h₂(x) = -x log₂ x - (1 - x) log₂ (1 - x)` (Lemma 18), in bits. -/
noncomputable def h2 (x : ℝ) : ℝ := Real.binEntropy x / Real.log 2

end FTInterfacesQLDPC


