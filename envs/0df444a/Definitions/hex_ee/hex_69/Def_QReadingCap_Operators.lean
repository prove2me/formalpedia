-- Prove2me | Definitions.hex_ee.hex_69.Def_QReadingCap_Operators
-- name    : QReadingCap_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:08.63897+00:00
-- url     : https://prove2.me/theorems/ee697e75-34f7-562a-89f5-deca7c413ecf
-- title:
--   States, Kraus channels, POVMs, partial traces, entropy and (conditional) mutual information in bits; memory cells
-- statement:
--   A system is an index type $\alpha$ (the labels of an orthonormal basis $|i\rangle$): a finite type for a finite-dimensional system, $\mathbb N$ for a bosonic mode or a separable register. An operator is its matrix $A_{ij}=\langle i|A|j\rangle$; all infinite sums are sums of matrix entries (absolutely convergent on the trace-class inputs used), and on finite types they are finite sums.
--
--   - **Positive operator / state**: every finite principal compression is positive semidefinite; a **state** is positive with $\sum_i\rho_{ii}=1$ (Section II-A).
--   - **Kraus channel**: a family $\{K_l\}$ (countable $l$) with square-summable columns and $\sum_lK_l^\dagger K_l=I$ entrywise; it acts by $X\mapsto\sum_lK_lXK_l^\dagger$. `IsKrausChannel` = given by a Kraus family indexed by $\mathbb N$.
--   - **Ampliation** $(\mathrm{id}_R\otimes\Phi)(X)$: $\Phi$ applied to each block $X_{rr'}$, reference $R$ on the left.
--   - **POVM**: finitely many positive operators summing to $I$; $\operatorname{Tr}(\Lambda\rho)=\sum_i\sum_j\Lambda_{ij}\rho_{ji}$.
--   - **Partial traces** over the left/right factor; **entropy** $H(\rho)=-\operatorname{Tr}\rho\log_2\rho$ in bits ($0\log0=0$), the published `DepolGaussian.vnEntropy`, as a real number.
--   - $I(A;B)=H(A)+H(B)-H(AB)$, $I(X;B|R)=H(XR)+H(RB)-H(XRB)-H(R)$ (II.11), $I(XR;B)=H(XR)+H(B)-H(XRB)$ for states on $X\otimes(R\otimes B)$.
--   - **cq state** $\sum_xp(x)|x\rangle\langle x|\otimes\sigma^x$; probability vectors on a finite alphabet; $\bigotimes_{i<n}\sigma_i$ and $\bigotimes_{i<n}\Phi_i$ over `Fin n`; $|\psi\rangle\langle\psi|$; the **maximally entangled state** $\Phi_{RB'}$, $|\Phi\rangle=d^{-1/2}\sum_j|j\rangle|j\rangle$, $R\cong B'$.
--   - A **memory cell** $\{N^x\}_{x\in X}$ (p. 3) is a family of maps on operators indexed by the alphabet; `cellOfQChannels` makes one from published `WildeQIT.QChannel`s; `IsChannelMap` says a finite-dimensional map is a channel (has a Kraus form).
--
--   **Formalization Note** `ent` is the real part (`toReal`) of an $[0,\infty]$-valued entropy; it is applied only to states of finite entropy (all finite-dimensional states and the thermal states of Section VI-B).
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Section II-A (pp. 2–3) and Section II-B (p. 3, (II.5), (II.10), (II.11))

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators

/-!
Das, Wilde, *Quantum reading capacity: General definition and bounds*, arXiv:1703.03706v3,
Section II-A (pp. 2–3) and Section II-B (p. 3): states, POVMs, channels, memory cells, partial
traces, entropies and (conditional) mutual informations in bits.

A system is an index type `α` (the label set of an orthonormal basis `|i⟩`): a finite type for a
finite-dimensional system, `ℕ` for the single bosonic mode (Fock basis) or a separable reference
system. An operator is its matrix `A i j = ⟨i|A|j⟩ : Matrix α β ℂ`; every infinite sum is a `tsum`
of matrix entries (absolutely convergent on trace-class inputs, the only inputs used). On a finite
type every `tsum` is a finite sum.

* `IsPos A`: every finite principal compression of `A` is positive semidefinite (for a finite type:
  `A` is positive semidefinite).
* `IsState ρ`: a density operator, `IsPos ρ` with `∑ᵢ ρᵢᵢ = 1`.
* `IsKraus K`: `{K_l}` (countable `l`) is a Kraus family of a channel, `∑_l K_l† K_l = I`
  (entrywise, with square-summable columns).
* `applyK K X = ∑_l K_l X K_l†`; `IsKrausChannel Φ`: `Φ = applyK K` for a Kraus family indexed by `ℕ`
  (every channel between separable systems has one, padding with zero operators).
* `ampl Φ X = (id_R ⊗ Φ)(X)`, blockwise, the reference system `R` on the left.
* `IsPOVM Λ`: positive operators summing to the identity; `trProd Λ ρ = Tr(Λ ρ)`.
* `trL`, `trR`: partial traces over the left / right factor.
* `ent ρ = H(ρ) = −Tr ρ log₂ ρ` (bits; `0 log 0 = 0`), the real value of the published
  `DepolGaussian.vnEntropy` (read off a spectral decomposition).
* `mutualInfo`, `condMI`, `mutualInfoXRgB`: `I(A;B)`, `I(X;B|R)`, `I(XR;B)` in bits.
* `cqState p σ = ∑ₓ p(x) |x⟩⟨x| ⊗ σˣ`; `IsProb p`: a probability distribution on a finite alphabet.
* `tensorState`, `tensorMap`: `⊗ᵢ σᵢ` and `⊗ᵢ Φᵢ` over `Fin n`.
* `Cell X B' B`: a memory cell `{N^x}_{x ∈ X}`, a family of maps on operators;
  `cellOfQChannels` turns a family of finite-dimensional channels into a cell.
* `maxEnt`: the maximally entangled state `Φ_{RB'}` with `R ≅ B'`.
-/

open scoped Matrix ComplexConjugate ComplexOrder Kronecker

noncomputable section

namespace QReadingCap

attribute [local instance] Classical.propDecidable

/-- `A` is a positive operator: every finite principal compression `P_s A P_s` is positive
semidefinite. For a finite index type this is `A.PosSemidef`. -/
def IsPos {α : Type} (A : Matrix α α ℂ) : Prop :=
  ∀ s : Finset α, (Matrix.of fun i j : s => A i j).PosSemidef

/-- A density operator (state): positive with trace `∑ᵢ ρᵢᵢ = 1`. -/
def IsState {α : Type} (ρ : Matrix α α ℂ) : Prop :=
  IsPos ρ ∧ HasSum (fun i => ρ i i) 1

/-- A Kraus family `{K_l}` of a channel from `α` to `β`: the columns of every `K_l` are square
summable and `∑_l K_l† K_l = I` entrywise. -/
def IsKraus {κ α β : Type} (K : κ → Matrix β α ℂ) : Prop :=
  (∀ l a, Summable fun b => ‖K l b a‖ ^ 2) ∧
  ∀ a a', HasSum (fun l => ∑' b, star (K l b a) * K l b a') (if a = a' then 1 else 0)

/-- The action `X ↦ ∑_l K_l X K_l†` of a Kraus family. -/
def applyK {κ α β : Type} (K : κ → Matrix β α ℂ) (X : Matrix α α ℂ) : Matrix β β ℂ :=
  fun b b' => ∑' l, ∑' a, ∑' a', K l b a * X a a' * star (K l b' a')

/-- `Φ` is a quantum channel given by a Kraus family indexed by `ℕ` (any countable Kraus family can
be padded with zero operators). -/
def IsKrausChannel {α β : Type} (Φ : Matrix α α ℂ → Matrix β β ℂ) : Prop :=
  ∃ K : ℕ → Matrix β α ℂ, IsKraus K ∧ Φ = applyK K

/-- `(id_R ⊗ Φ)(X)`, the reference system `R` on the left: `Φ` acts on every block
`X_{r r'} = (⟨r| ⊗ I) X (|r'⟩ ⊗ I)`. For a linear `Φ` this is the tensor product map. -/
def ampl {R α β : Type} (Φ : Matrix α α ℂ → Matrix β β ℂ) (X : Matrix (R × α) (R × α) ℂ) :
    Matrix (R × β) (R × β) ℂ :=
  fun p q => Φ (fun a a' => X (p.1, a) (q.1, a')) p.2 q.2

/-- `Tr(Λ ρ) = ∑ᵢ ∑ⱼ Λᵢⱼ ρⱼᵢ`. -/
def trProd {α : Type} (Λ ρ : Matrix α α ℂ) : ℂ :=
  ∑' i, ∑' j, Λ i j * ρ j i

/-- A POVM with finitely many outcomes: positive operators summing to the identity. -/
def IsPOVM {M α : Type} [Fintype M] (Λ : M → Matrix α α ℂ) : Prop :=
  (∀ m, IsPos (Λ m)) ∧ ∑ m, Λ m = 1

/-- Partial trace over the left factor: `Tr_A X` for `X` on `A ⊗ B`. -/
def trL {α β : Type} (X : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  fun b b' => ∑' a, X (a, b) (a, b')

/-- Partial trace over the right factor: `Tr_B X` for `X` on `A ⊗ B`. -/
def trR {α β : Type} (X : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun a a' => ∑' b, X (a, b) (a', b)

/-- Von Neumann entropy in bits, `H(ρ) = −Tr ρ log₂ ρ` (`0 log 0 = 0`), as a real number: the value
of the published `DepolGaussian.vnEntropy` (which is `∑ᵢ −λᵢ log₂ λᵢ ∈ [0, ∞]` over a spectral
decomposition). Every use is on a state of finite entropy. -/
def ent {α : Type} (ρ : Matrix α α ℂ) : ℝ :=
  (DepolGaussian.vnEntropy ρ).toReal

/-- Quantum mutual information `I(A;B)_ρ = H(A) + H(B) − H(AB)` of `ρ` on `A ⊗ B` (bits). -/
def mutualInfo {α β : Type} (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  ent (trR ρ) + ent (trL ρ) - ent ρ

/-- The marginal on `X R` of a state on `X ⊗ (R ⊗ B)` (trace over `B`). -/
def margXR {χ ρ β : Type} (ω : Matrix (χ × (ρ × β)) (χ × (ρ × β)) ℂ) : Matrix (χ × ρ) (χ × ρ) ℂ :=
  fun p q => ∑' b, ω (p.1, (p.2, b)) (q.1, (q.2, b))

/-- Conditional mutual information `I(X;B|R)_ω = H(XR) + H(RB) − H(XRB) − H(R)` of `ω` on
`X ⊗ (R ⊗ B)` (bits), Eq. (II.11). -/
def condMI {χ ρ β : Type} (ω : Matrix (χ × (ρ × β)) (χ × (ρ × β)) ℂ) : ℝ :=
  ent (margXR ω) + ent (trL ω) - ent ω - ent (trR (trL ω))

/-- `I(XR;B)_τ = H(XR) + H(B) − H(XRB)` of `τ` on `X ⊗ (R ⊗ B)` (bits). -/
def mutualInfoXRgB {χ ρ β : Type} (τ : Matrix (χ × (ρ × β)) (χ × (ρ × β)) ℂ) : ℝ :=
  ent (margXR τ) + ent (trL (trL τ)) - ent τ

/-- A probability distribution on a finite alphabet. -/
def IsProb {χ : Type} [Fintype χ] (p : χ → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- The classical–quantum state `∑ₓ p(x) |x⟩⟨x|_X ⊗ σˣ` on `X ⊗ B`. -/
def cqState {χ β : Type} (p : χ → ℝ) (σ : χ → Matrix β β ℂ) : Matrix (χ × β) (χ × β) ℂ :=
  fun a b => if a.1 = b.1 then (p a.1 : ℂ) * σ a.1 a.2 b.2 else 0

/-- `ρ ⊗ σ` with the first factor on the left. -/
def tensor2 {α β : Type} (ρ : Matrix α α ℂ) (σ : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun p q => ρ p.1 q.1 * σ p.2 q.2

/-- `⊗_{i<n} σᵢ` on `B^n`, indexed by `Fin n → β` (factor `i` is the `i`-th system). -/
def tensorState {n : ℕ} {β : Type} (σ : Fin n → Matrix β β ℂ) :
    Matrix (Fin n → β) (Fin n → β) ℂ :=
  fun y y' => ∏ i, σ i (y i) (y' i)

/-- `⊗_{i<n} Φᵢ` for linear maps on finite systems: on `|a⟩⟨a'|` it gives `⊗ᵢ Φᵢ(|aᵢ⟩⟨a'ᵢ|)`,
extended linearly. -/
def tensorMap {n : ℕ} {α β : Type} [Fintype α] (Φ : Fin n → Matrix α α ℂ → Matrix β β ℂ)
    (X : Matrix (Fin n → α) (Fin n → α) ℂ) : Matrix (Fin n → β) (Fin n → β) ℂ :=
  fun y y' => ∑ a, ∑ a', X a a' * ∏ i, Φ i (Matrix.single (a i) (a' i) 1) (y i) (y' i)

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def pure {α : Type} (ψ : α → ℂ) : Matrix α α ℂ :=
  fun i j => ψ i * conj (ψ j)

/-- The maximally entangled state `Φ_{RB'} = |Φ⟩⟨Φ|`, `|Φ⟩ = d^{-1/2} ∑ⱼ |j⟩_R |j⟩_{B'}` with
`R ≅ B'` (`d = |B'|`). -/
def maxEnt (β : Type) [Fintype β] : Matrix (β × β) (β × β) ℂ :=
  fun p q => if p.1 = p.2 ∧ q.1 = q.2 then ((Fintype.card β : ℂ))⁻¹ else 0

/-- A memory cell `{N^x}_{x ∈ X}` with input system `B'` and output system `B`: one map on operators
per letter of the alphabet `X` (Section II-A, p. 3). -/
abbrev Cell (χ β' β : Type) := χ → Matrix β' β' ℂ → Matrix β β ℂ

/-- The memory cell of a family of finite-dimensional quantum channels (published
`WildeQIT.QChannel`, Kraus form). -/
def cellOfQChannels {χ β' β : Type} [Fintype β'] [Fintype β] [DecidableEq β']
    (N : χ → WildeQIT.QChannel β' β) : Cell χ β' β :=
  fun x X => (N x).apply X

/-- A map between finite systems is a quantum channel: it is the action of a Kraus family
(published `WildeQIT.QChannel`). -/
def IsChannelMap {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (Φ : Matrix α α ℂ → Matrix β β ℂ) : Prop :=
  ∃ N : WildeQIT.QChannel α β, ∀ X, Φ X = N.apply X

end QReadingCap


