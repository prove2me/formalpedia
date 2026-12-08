-- Prove2me | Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
-- name    : FTQLPhases_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:16.814356+00:00
-- url     : https://prove2.me/theorems/10a336fa-4593-5d61-ad19-a56bba6835d6
-- title:
--   Qudit systems, states, channels, supports of operators and channels, and $1/\Omega(\mathrm{poly}(n))$ smallness
-- statement:
--   A system is a finite set $V$ of qudits of local dimension $d$, with Hilbert space $\bigotimes_{q\in V}\mathbb C^d$ and computational basis indexed by configurations $x:V\to\mathbb Z_d$. States are density operators, the trace distance is $\|X-Y\|_1$ (trace norm, not halved) and channels are the maps with a Choi–Kraus representation (Eq. (14)).
--
--   An operator $K$ is **supported in** $A\subseteq V$ if $K=k_A\otimes I_{V\setminus A}$; a channel is supported in $A$ if it has a Kraus representation by operators supported in $A$, and $\operatorname{supp}\Phi$ is the intersection of all such $A$ (equivalently the union of the supports of the Pauli components of its Kraus operators, Eq. (E5)). $\rho_A\otimes\sigma_{V\setminus A}$ denotes the product operator.
--
--   Families are indexed by $k$, the $k$-th system having $n_k=|V_k|$ qudits. A quantity $f$ is $1/\Omega(\mathrm{poly}(n))$ (Eq. (1)) if $f(k)\le C(n_k+1)^{-c}$ for constants $C,c>0$ and all $k$; uniformly over sets when quantified over states. $O(\mathrm{polylog}(n))$ and $O(1)$ are read with constants uniform over the family.
--
--   **Formalization Note** Qudits added or traced out by a gate (p. 3) are idle qudits of the register held in a fixed state; adding or discarding them is a local reset channel. For real-valued $f$, a bound for all $k$ is the same as a bound for all large $n$ with a larger constant.
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Section II, p. 3, Eq. (1); Eq. (14), p. 6; Eq. (E5), p. 33

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

/-!
# Qudit systems, states, channels, supports and asymptotic smallness

Coane, Gu, Kubica, *Fault Tolerant Quantum Phases of Matter*, arXiv:2609.39879v1,
Section II (p. 3), Eq. (1), Eq. (14), Definition 3 (p. 5), Definition 11 (p. 11).

**Formalization Note.**
* A system is a finite set `V` of qudits of local dimension `d`; its Hilbert space is
  `⊗_{q ∈ V} ℂ^d`, with computational basis indexed by configurations `V → ZMod d`. Operators are
  complex matrices indexed by configurations. States are density operators
  (`WildeQIT.IsDensityOperator`), the trace distance is the trace norm `‖X − Y‖₁`
  (`WildeQIT.traceNorm`, not halved), channels are the maps with a Choi–Kraus representation
  (`WildeQIT.QChannel`).
* Qudits that a local channel gate adds or traces out (p. 3) are idle qudits of `V` held in a fixed
  state; adding/tracing out is a local reset channel on them.
* `OpSuppIn K A`: the operator `K` acts as `k ⊗ I_{V∖A}`. A channel is supported in `A` when it has
  a Kraus representation by operators supported in `A`; `chanSupp Φ` is the intersection of all
  such `A` (the union of the supports of the Pauli components of its Kraus operators, Eq. (E5)).
* Families: every asymptotic object is a family indexed by `k : ℕ`; the `k`-th system has
  `n k = card (V k)` qudits. `f = 1/Ω(poly(n))` (Eq. (1)) is `PolySmall`:
  `f k ≤ C (n k + 1)^{−c}` for constants `C, c > 0` and all `k` (for real-valued `f` this is the
  same as the bound for all large `n`). When quantified over a set of states it is read uniformly
  over the set (`UnifSmall`), as Definition 7 writes explicitly.
-/

open Matrix

namespace FTQLPhases

/-- Computational-basis configurations of the qudits `V` of local dimension `d`. -/
abbrev Cfg (V : Type) (d : ℕ) : Type := V → ZMod d

/-- Operators on `⊗_{q ∈ V} ℂ^d`. -/
abbrev Op (V : Type) (d : ℕ) : Type := Matrix (Cfg V d) (Cfg V d) ℂ

/-- Linear maps from operators on `a` to operators on `b` (superoperators). -/
abbrev SupOp (a b : Type) : Type := Matrix a a ℂ → Matrix b b ℂ

/-- A quantum channel (CPTP map), in Choi–Kraus form (Eq. (14)). -/
def IsChannel {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (f : SupOp a b) : Prop :=
  ∃ N : WildeQIT.QChannel a b, ∀ X, N.apply X = f X

/-- A (mixed) state: a density operator. -/
def IsState {a : Type} [Fintype a] (ρ : Matrix a a ℂ) : Prop := WildeQIT.IsDensityOperator ρ

/-- Trace distance `‖X − Y‖₁` (trace norm, not halved). -/
noncomputable def trDist {a : Type} [Fintype a] [DecidableEq a] (X Y : Matrix a a ℂ) : ℝ :=
  WildeQIT.traceNorm (X - Y)

section Support

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d]

/-- `K` acts as `k ⊗ I_{V∖A}`: its entries vanish unless the configurations agree off `A`, and
then depend only on the configurations on `A`. -/
def OpSuppIn (K : Op V d) (A : Finset V) : Prop :=
  (∀ x y : Cfg V d, (∃ q, q ∉ A ∧ x q ≠ y q) → K x y = 0) ∧
  (∀ x y x' y' : Cfg V d, (∀ q ∈ A, x q = x' q ∧ y q = y' q) →
      (∀ q, q ∉ A → x q = y q) → (∀ q, q ∉ A → x' q = y' q) → K x y = K x' y')

/-- A channel is supported in `A` if it has a Kraus representation by operators supported in `A`
(equivalently it is `Ψ_A ⊗ id_{V∖A}`). -/
def ChannelSuppIn (f : SupOp (Cfg V d) (Cfg V d)) (A : Finset V) : Prop :=
  ∃ N : WildeQIT.QChannel (Cfg V d) (Cfg V d), (∀ X, N.apply X = f X) ∧ ∀ i, OpSuppIn (N.K i) A

/-- The support of an operator: the intersection of all sets it is supported in. -/
noncomputable def opSupp (K : Op V d) : Finset V := by
  classical exact Finset.univ.filter (fun q => ∀ A : Finset V, OpSuppIn K A → q ∈ A)

/-- The support `supp Φ` of a channel: the intersection of all sets it is supported in. -/
noncomputable def chanSupp (f : SupOp (Cfg V d) (Cfg V d)) : Finset V := by
  classical exact Finset.univ.filter (fun q => ∀ A : Finset V, ChannelSuppIn f A → q ∈ A)

/-- Restriction of a configuration to the qudits of `A`. -/
def restr (A : Finset V) (x : Cfg V d) : (↥A → ZMod d) := fun q => x q

/-- The product operator `ρ_A ⊗ σ_{V∖A}` for an operator `ρ_A` on the qudits of `A` and `σ` on the
qudits of the complement. -/
def tensorSplit (A : Finset V) (ρA : Matrix (↥A → ZMod d) (↥A → ZMod d) ℂ)
    (σB : Matrix (↥(Aᶜ) → ZMod d) (↥(Aᶜ) → ZMod d) ℂ) : Op V d :=
  Matrix.of fun x y => ρA (restr A x) (restr A y) * σB (restr Aᶜ x) (restr Aᶜ y)

end Support

section Asymptotics

/-- The number of qudits `n k = |V k|` of the `k`-th system of a family. -/
def famSize (V : ℕ → Type) [∀ k, Fintype (V k)] (k : ℕ) : ℕ := Fintype.card (V k)

/-- `f = 1/Ω(poly(n))` along a family with system sizes `n k` (Eq. (1)). -/
def PolySmall (n : ℕ → ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k, f k ≤ C * ((n k : ℝ) + 1) ^ (-c)

/-- `f k x = 1/Ω(poly(n))` uniformly over `x ∈ S k`. -/
def UnifSmall (n : ℕ → ℕ) {α : ℕ → Type} (S : ∀ k, Set (α k)) (f : ∀ k, α k → ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k, ∀ x ∈ S k, f k x ≤ C * ((n k : ℝ) + 1) ^ (-c)

/-- `f = O(polylog(n))`. -/
def PolylogBounded (n : ℕ → ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ C a : ℝ, 0 < C ∧ ∀ k, f k ≤ C * Real.log ((n k : ℝ) + 2) ^ a

/-- `f = O(1)`, uniformly over the family. -/
def UnifBounded (f : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ k, f k ≤ C

end Asymptotics

end FTQLPhases


