-- Prove2me | Definitions.hex_33.hex_7c.Def_ChainMapHierarchy_Qubits
-- name    : ChainMapHierarchy_Qubits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:24:12.54252+00:00
-- url     : https://prove2.me/theorems/337c00b4-8b5e-50b0-8039-1af7c8420bc1
-- title:
--   Qubit operators, Pauli operators $Z_b$, $X_a$, gates, circuits and depth, stabilizer code spaces and single-qubit measurements
-- statement:
--   For a finite set of qubits $Q$: computational basis $\mathbb F_2^Q$, states $\mathbb F_2^Q\to\mathbb C$, operators as matrices. $Z_b=\prod_eZ_e^{b_e}$ and $X_a=\prod_eX_e^{a_e}$ (Eq. (14)); the diagonal gate $\exp(i\pi P(n))$, $|s\rangle\mapsto(-1)^{P(s)}|s\rangle$ (Eqs. (27), (69)); the group commutator $[A,B]_{\rm grp}=B^\dagger A^\dagger BA$ (below Eq. (26)); the gates $C^{|S|-1}Z$, $CZ$, $S=\mathrm{diag}(1,i)$, $S^\dagger$, $H$, $\mathrm{CNOT}$, and arbitrary unitaries on at most $k$ qubits ("few-body", footnote 2).
--
--   A **circuit** is a list of layers, each a list of gates of a gate set with pairwise disjoint supports; its **depth** is the number of layers (p. 24). The **code space** of $Z$-checks and $X$-checks is the joint $+1$ eigenspace of the $Z_z$ and $X_x$. An operator $U$ **implements** a logical operator $G$ with respect to logical basis states $|\bar s\rangle$ if $U|\bar s\rangle=\sum_tG_{ts}|\bar t\rangle$ for all $s$.
--
--   A **measurement** of all qubits of $A$ in the $X$ (or $Z$) basis with outcome string $m$ acts by the Kraus map $\langle b_m|\otimes1$ (unnormalized), where $|b_m\rangle$ is the product of the eigenstates $|\pm\rangle$ (or $|m_a\rangle$).
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Eqs. (14)-(15), (22)-(27), (33), (69)-(74); footnotes 1-3, pp. 3, 11-14, 24

import Mathlib

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

/-!
# Qubits, Pauli operators, gates, circuits, code spaces and measurements

arXiv:2609.02999v1, Eqs. (14)-(15) (p. 11), (22)-(23) (p. 12), (26)-(27) (p. 13), (33) (p. 14),
(69)-(70), (74) (p. 24), (95) (p. 29); footnotes 1-3 (p. 3).

* A system of qubits indexed by a finite type `Q` has the computational basis `Cfg Q = Q → 𝔽₂`
  (`0 ↦ |0⟩`, `1 ↦ |1⟩`); states are vectors `Cfg Q → ℂ` and operators are matrices over `Cfg Q`.
* `zOp b = ∏_e Z_e^{b_e}` and `xOp a = ∏_e X_e^{a_e}` for `b, a : Q → 𝔽₂` (Eq. (14)).
* `phaseOp P = exp(iπ P(n))` for an `𝔽₂`-valued function `P` of the occupation numbers
  `n_e = (1 - Z_e)/2` (Eqs. (27), (62), (69)): the diagonal operator `|s⟩ ↦ (-1)^{P(s)} |s⟩`.
* The group commutator is `[A, B]_grp = B† A† B A` (below Eq. (26)).
* A circuit is a list of layers; a layer is a list of gates with pairwise disjoint supports, and
  the depth is the number of layers (p. 24: "a given qubit can participate in at most one gate in
  each circuit layer").
-/

/-- Computational basis configurations of the qubits `Q`. -/
abbrev Cfg (Q : Type) := Q → ZMod 2

/-- State vectors of the qubits `Q`. -/
abbrev State (Q : Type) := Cfg Q → ℂ

/-- Operators on the qubits `Q`. -/
abbrev Op (Q : Type) [Fintype Q] := Matrix (Cfg Q) (Cfg Q) ℂ

/-- `(-1)^t` for `t ∈ 𝔽₂`. -/
def sgn2 (t : ZMod 2) : ℂ := if t = 0 then 1 else -1

/-- `i^k` for `k ∈ ℤ₄`. -/
def iPow4 (k : ZMod 4) : ℂ := Complex.I ^ k.val

variable {Q : Type} [Fintype Q]

/-- `b · s = Σ_e b_e s_e ∈ 𝔽₂`. -/
def dot (b s : Q → ZMod 2) : ZMod 2 := ∑ q, b q * s q

/-- `Z_b = ∏_e Z_e^{b_e}` (Eq. (14)). -/
def zOp (b : Q → ZMod 2) : Op Q := Matrix.diagonal fun s => sgn2 (dot b s)

/-- `X_a = ∏_e X_e^{a_e}` (Eq. (14)): `X_a |t⟩ = |t + a⟩`. -/
def xOp (a : Q → ZMod 2) : Op Q := Matrix.of fun s t => if s = t + a then 1 else 0

/-- The diagonal gate `exp(iπ P(n))`: `|s⟩ ↦ (-1)^{P(s)} |s⟩`. -/
def phaseOp (P : Cfg Q → ZMod 2) : Op Q := Matrix.diagonal fun s => sgn2 (P s)

/-- The group commutator `[A, B]_grp = B† A† B A` (below Eq. (26)). -/
def grpComm (A B : Op Q) : Op Q := Bᴴ * Aᴴ * B * A

/-- The multi-controlled `Z` gate `C^{|S|-1}Z` on the qubits of `S`: phase `-1` exactly when all
qubits of `S` are in `|1⟩` (`Z` for `|S| = 1`, `CZ` for `|S| = 2`, `CCZ` for `|S| = 3`). -/
def mczOp (S : Finset Q) : Op Q := phaseOp fun s => ∏ q ∈ S, s q

/-- `CZ_{q,q'} = (-1)^{n_q n_{q'}}`. -/
def czOp (q q' : Q) : Op Q := phaseOp fun s => s q * s q'

/-- `S_q = exp(iπ n_q / 2) = diag(1, i)` on qubit `q`. -/
def sOp (q : Q) : Op Q := Matrix.diagonal fun s => if s q = 0 then 1 else Complex.I

/-- `S_q† = diag(1, -i)` on qubit `q`. -/
def sdagOp (q : Q) : Op Q := Matrix.diagonal fun s => if s q = 0 then 1 else -Complex.I

/-- The Hadamard `H_q = (1/√2)[[1,1],[1,-1]]` on qubit `q`. -/
def hOp (q : Q) : Op Q :=
  Matrix.of fun s t => if ∀ r, r ≠ q → s r = t r then ((Real.sqrt 2)⁻¹ : ℂ) * sgn2 (s q * t q) else 0

/-- `CNOT_{c,t}` with control `c` and target `t ≠ c`: `|s⟩ ↦ |s + s_c e_t⟩`. -/
def cnotOp (c t : Q) : Op Q :=
  Matrix.of fun s s' => if s = s' + Pi.single t (s' c) then 1 else 0

/-- A gate: an operator together with the set of qubits it acts on. -/
structure Gate (Q : Type) [Fintype Q] where
  /-- the qubits the gate acts on -/
  supp : Finset Q
  /-- the operator -/
  op : Op Q

/-- The restriction of a configuration to a set of qubits. -/
def restrictCfg (S : Finset Q) (s : Cfg Q) : Cfg S := fun q => s q

/-- `U` acts only on the qubits of `S`, as a unitary: `U = u ⊗ 1` for a unitary `u` on `S`. -/
def ActsOn (S : Finset Q) (U : Op Q) : Prop :=
  ∃ u : Matrix (Cfg S) (Cfg S) ℂ, u ∈ unitary (Matrix (Cfg S) (Cfg S) ℂ) ∧
    U = Matrix.of fun s t =>
      if ∀ q, q ∉ S → s q = t q then u (restrictCfg S s) (restrictCfg S t) else 0

/-- Gate set: physical `CZ` gates on two distinct qubits. -/
def IsCZGate (g : Gate Q) : Prop := ∃ q q', q ≠ q' ∧ g = ⟨{q, q'}, czOp q q'⟩

/-- Gate set: multi-controlled `Z` gates `C^{|S|-1}Z` with `1 ≤ |S| ≤ k` (`Z`, `CZ`, …). -/
def IsMCZGateUpTo (k : ℕ) (g : Gate Q) : Prop :=
  ∃ S : Finset Q, 1 ≤ S.card ∧ S.card ≤ k ∧ g = ⟨S, mczOp S⟩

/-- Gate set: multi-controlled `Z` gates on exactly `k` qubits (`C^{k-1}Z`). -/
def IsMCZGateExactly (k : ℕ) (g : Gate Q) : Prop :=
  ∃ S : Finset Q, S.card = k ∧ g = ⟨S, mczOp S⟩

/-- Gate set: single-qubit Pauli `Z` gates. -/
def IsZGate (g : Gate Q) : Prop := ∃ q, g = ⟨{q}, mczOp {q}⟩

/-- Gate set: single-qubit `S` gates. -/
def IsSGate (g : Gate Q) : Prop := ∃ q, g = ⟨{q}, sOp q⟩

/-- Gate set: single-qubit `S†` gates. -/
def IsSdagGate (g : Gate Q) : Prop := ∃ q, g = ⟨{q}, sdagOp q⟩

/-- Gate set: single-qubit Hadamard gates. -/
def IsHGate (g : Gate Q) : Prop := ∃ q, g = ⟨{q}, hOp q⟩

/-- Gate set: `CNOT` gates between two distinct qubits. -/
def IsCNOTGate (g : Gate Q) : Prop := ∃ c t, c ≠ t ∧ g = ⟨{c, t}, cnotOp c t⟩

/-- Gate set: arbitrary (possibly non-local) unitaries acting on at most `k` qubits
(footnote 2: "few-body gates"). -/
def IsFewBodyGate (k : ℕ) (g : Gate Q) : Prop := g.supp.card ≤ k ∧ ActsOn g.supp g.op

/-- The operator of a layer of gates. -/
def layerOp (L : List (Gate Q)) : Op Q := (L.map Gate.op).prod

/-- A layer of gates from the gate set `G`: gates with pairwise disjoint supports. -/
def IsLayer (G : Gate Q → Prop) (L : List (Gate Q)) : Prop :=
  (∀ g ∈ L, G g) ∧ L.Pairwise fun g h => Disjoint g.supp h.supp

/-- The operator of a circuit (layers applied first to last). -/
def circuitOp (Ls : List (List (Gate Q))) : Op Q := (Ls.map layerOp).reverse.prod

/-- `U` is implemented by a circuit of depth at most `D` whose gates belong to `G`. -/
def HasDepthAtMost (G : Gate Q → Prop) (D : ℕ) (U : Op Q) : Prop :=
  ∃ Ls : List (List (Gate Q)), (∀ L ∈ Ls, IsLayer G L) ∧ Ls.length ≤ D ∧ circuitOp Ls = U

/-- The stabilizer code space of `Z`-type checks `Zc` and `X`-type checks `Xc`: the joint `+1`
eigenspace of the operators `Z_z` (`z ∈ Zc`) and `X_x` (`x ∈ Xc`). -/
def codeSpaceOf (Zc Xc : Set (Q → ZMod 2)) : Submodule ℂ (State Q) :=
  (⨅ z ∈ Zc, LinearMap.ker (Matrix.mulVecLin (zOp z) - LinearMap.id)) ⊓
    (⨅ x ∈ Xc, LinearMap.ker (Matrix.mulVecLin (xOp x) - LinearMap.id))

/-- `U` maps the subspace `V` into itself. -/
def Preserves (U : Op Q) (V : Submodule ℂ (State Q)) : Prop := ∀ ψ ∈ V, U *ᵥ ψ ∈ V

/-- `U` implements the logical operator `G` (a matrix on the logical configurations `Cfg L`) with
respect to the logical basis states `st s`: `U |s̄⟩ = Σ_t G_{t s} |t̄⟩` for every `s`. -/
def Implements {L : Type} [Fintype L] (st : Cfg L → State Q) (U : Op Q) (G : Op L) : Prop :=
  ∀ s, U *ᵥ st s = ∑ t, G t s • st t

/-- The product state of two subsystems. -/
def tensorState {A B : Type} (φ : State A) (ψ : State B) : State (A ⊕ B) :=
  fun z => φ (fun a => z (Sum.inl a)) * ψ (fun b => z (Sum.inr b))

/-- The amplitude `⟨b | x⟩` of the single-qubit measurement eigenstate with outcome `m` against
the computational basis state `|x⟩`: for a `Z`-measurement `|b⟩ = |m⟩`; for an `X`-measurement
`|b⟩ = |+⟩` (`m = 0`) or `|-⟩` (`m = 1`). -/
def basisAmp (isX : Bool) (m x : ZMod 2) : ℂ :=
  if isX then ((Real.sqrt 2)⁻¹ : ℂ) * sgn2 (m * x) else if x = m then 1 else 0

/-- The product of single-qubit measurement eigenstates with outcomes `m` (all in the `X` basis
if `isX`, all in the `Z` basis otherwise). -/
def measState {A : Type} [Fintype A] (isX : Bool) (m : Cfg A) : State A :=
  fun x => ∏ a, basisAmp isX (m a) (x a)

/-- The Kraus map of the projective measurement of every qubit of `A` (in the `X` basis if `isX`,
in the `Z` basis otherwise) with outcome string `m`, applied to a state of `A ⊕ B`: the
(unnormalized) post-measurement state of `B`, `(⟨b_m| ⊗ 1) Φ`. The full post-measurement state is
the product `|b_m⟩ ⊗ (⟨b_m| ⊗ 1) Φ`. -/
def kraus {A B : Type} [Fintype A] (isX : Bool) (m : Cfg A) (Φ : State (A ⊕ B)) : State B :=
  fun y => ∑ x : Cfg A, measState isX m x * Φ (Sum.elim x y)

/-- The projection of a state of `A ⊕ B` onto the outcome `m` of the measurement of `A`:
`(|b_m⟩⟨b_m| ⊗ 1) Φ`. -/
def projMeas {A B : Type} [Fintype A] (isX : Bool) (m : Cfg A) (Φ : State (A ⊕ B)) :
    State (A ⊕ B) :=
  fun z => measState isX m (fun a => z (Sum.inl a)) *
    ∑ x : Cfg A, measState isX m x * Φ (Sum.elim x fun b => z (Sum.inr b))

end ChainMapHierarchy


