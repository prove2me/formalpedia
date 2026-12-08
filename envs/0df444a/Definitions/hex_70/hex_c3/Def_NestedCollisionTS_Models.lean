-- Prove2me | Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
-- name    : NestedCollisionTS_Models
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:05:46.136454+00:00
-- url     : https://prove2.me/theorems/70c309ba-416f-53aa-873a-dbcb7f46ee00
-- title:
--   Space-bounded quantum and classical query algorithms for ℓ-Nested Collision Finding, the FLIP model, and classical H-query algorithms
-- statement:
--   - **Quantum programs** (`QStep`) on a register $Q$: a channel on $Q$, a query to $H:[M]\to[2^n]$ or a query to $G:[M]^\ell\to[2^k]$ through a port. Semantics: `runStd` (both queries standard oracles), `runPhase` (both phase oracles), `runWrite` ($H$ by phase oracle, a $G$-query $|x,u\rangle$ xors $u$ into entry $x$ of a separate output register $R=([M]^\ell\to[2^k])$, the `HaO`/`Output` gate). `numH`, `numG`, `numQ` count the queries.
--   - **`QAlg`** (Definition 6.1, Section 9.2): register $Q$, initial basis state, a program depending on the target $y$, and the decoding of the final measurement into two tuples. Space $S$ means $|Q|\le2^S$ (an $S$-qubit register is $Q=\{0,1\}^S$; a channel between queries is a unitary on $Q$ and a fresh ancilla that is then discarded, p. 52). `success D` is the probability, over uniform $H$, $G$, the target $y\sim\mathcal D$ and the measurement, that the output solves $\ell$-Nested Collision Finding.
--   - **`CAlg`** (classical, the standard branching-program model, which the paper does not spell out): a finite state set ($S$ bits when at most $2^S$ states), randomized stochastic transitions, queries reading an address from the state and storing the answer; the output is decoded from the final state.
--   - **`FlipAlg`** (Section 9.1): a classical program whose $G$-queries are `FLIP(t)` calls. Each flips the bit of $t$ in a write-only $M^\ell$-bit memory and returns $g(t)$ for a uniformly random $g:[M]^\ell\to[N_0]$ (lazy sampling). `foundSameSum` is the number of valid tuples with bit $1$ if they all have one common $H$-sum, else $0$ (p. 52). `expectedFound` is its expectation.
--   - **`HQueryAlg`** (Section 7.1): a randomized, adaptive classical algorithm making $T$ queries to $H$ with unbounded memory. Its $t$-th query is a function of the seed and the earlier answers, and its output is a set of tuples. `queried` is the set of queried points; `countSumIn` counts valid tuples of a given sum.
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Definition 6.1 (p. 26), Section 7.1 (pp. 28-30), Section 9.1 (pp. 51-52), Section 9.2 (pp. 52-57)

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic

set_option autoImplicit false

/-!
# Query algorithms for ℓ-Nested Collision Finding: quantum and classical, space-bounded

Hao, Huang, Liu, arXiv:2602.23763v3: Definition 6.1 (p. 26); the quantum space-bounded model of
Section 9.2 (pp. 52-53, 56-57); the classical model (pp. 5, 51-52, 63); classical query
algorithms of Section 7.1 (pp. 28-30); the FLIP write-only memory of Section 9.1 (pp. 51-52).

**Quantum programs.** A program on a finite working register `Q` is a list of steps: a quantum
channel on `Q` (between two queries the algorithm may apply a unitary across `Q` and a fresh
ancilla of any size and then discard the ancilla, p. 52; by Stinespring these are exactly the
channels on `Q`), a query to `H : [M] → [2^n]`, or a query to `G : [M]^ℓ → [2^k]`, each through a
query port into `Q` (`Port`, see `Def_NestedCollisionTS_Basic`).
* `runStd H G`: both queries are standard oracles `StO` (p. 14); the model of Definition 6.1.
* `runPhase H G`: both queries are phase oracles `PhO` (p. 15); this is also the action of a
  Hadamard-oracle (`HaO`) query to a classical `G` (phase kick-back, p. 55).
* `runWrite H`: `H` by `PhO`, while a `G`-query `|x, u⟩` xors `u` into entry `x` of a separate
  register `R = ([M]^ℓ → [2^k])` (the `HaO` query on `R`, p. 53, identical to the `Output` gate,
  p. 14); `R` is not part of the working space.

**Space.** The space of a quantum algorithm is `S` when `|Q| ≤ 2^S` (an `S`-qubit register is
`Q = {0,1}^S`; any register of dimension `≤ 2^S` embeds in `S` qubits). Oracle registers, `R` and
the discarded ancillas are not counted (pp. 52-53). The classical space is `S` when the state set
between steps has at most `2^S` elements (`S` bits); transitions are randomized and
computationally unbounded; a query reads an address from the state and stores the answer in the
state. The paper does not define the classical model formally (p. 5); this is the standard
branching-program model.

**Queries.** `T` counts all oracle calls (to `H` and to `G`).
-/

namespace NestedCollisionTS

open scoped Matrix

/-! ### Quantum programs -/

/-- One step of a quantum query program on the working register `Q`: a channel on `Q`, a query
to `H : [M] → [2^n]` or a query to `G : [M]^ℓ → [2^k]` through a port. -/
inductive QStep (Q : Type) [Fintype Q] [DecidableEq Q] (M l n k : ℕ) : Type 1
  | chan (Φ : Channel Q)
  | qH (p : Port Q (Fin M) (Fin (2 ^ n)))
  | qG (p : Port Q (Tup M l) (Fin (2 ^ k)))

variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n k : ℕ}

/-- Is the step a query to `H`? -/
def QStep.isH : QStep Q M l n k → Bool
  | .qH _ => true
  | _ => false

/-- Is the step a query to `G`? -/
def QStep.isG : QStep Q M l n k → Bool
  | .qG _ => true
  | _ => false

/-- Number of `H`-queries of a program. -/
def numH (prog : List (QStep Q M l n k)) : ℕ := (prog.filter QStep.isH).length

/-- Number of `G`-queries of a program. -/
def numG (prog : List (QStep Q M l n k)) : ℕ := (prog.filter QStep.isG).length

/-- Total number of oracle queries of a program. -/
def numQ (prog : List (QStep Q M l n k)) : ℕ := numH prog + numG prog

/-- One step, standard oracles for `H` and `G` (Definition 6.1 model). -/
noncomputable def QStep.std (H : Fin M → Fin (2 ^ n)) (G : Tup M l → Fin (2 ^ k)) :
    QStep Q M l n k → Matrix Q Q ℂ → Matrix Q Q ℂ
  | .chan Φ => Φ.apply
  | .qH p => conj (p.stO H)
  | .qG p => conj (p.stO G)

/-- One step, phase oracles for `H` and `G`. -/
noncomputable def QStep.phase (H : Fin M → Fin (2 ^ n)) (G : Tup M l → Fin (2 ^ k)) :
    QStep Q M l n k → Matrix Q Q ℂ → Matrix Q Q ℂ
  | .chan Φ => Φ.apply
  | .qH p => conj (p.phO H)
  | .qG p => conj (p.phO G)

/-- Run a program with standard oracles `StO_H`, `StO_G` from the density matrix `ρ`. -/
noncomputable def runStd (H : Fin M → Fin (2 ^ n)) (G : Tup M l → Fin (2 ^ k))
    (prog : List (QStep Q M l n k)) (ρ : Matrix Q Q ℂ) : Matrix Q Q ℂ :=
  prog.foldl (fun σ s => s.std H G σ) ρ

/-- Run a program with phase oracles `PhO_H`, `PhO_G` (equivalently `HaO` queries to a classical
`G`) from the density matrix `ρ`. -/
noncomputable def runPhase (H : Fin M → Fin (2 ^ n)) (G : Tup M l → Fin (2 ^ k))
    (prog : List (QStep Q M l n k)) (ρ : Matrix Q Q ℂ) : Matrix Q Q ℂ :=
  prog.foldl (fun σ s => s.phase H G σ) ρ

/-- The output register `R`: one `k`-bit entry per `ℓ`-tuple (Sections 8, 9.2). -/
abbrev OutReg (M l k : ℕ) := Tup M l → Fin (2 ^ k)

/-- Decidable equality of output-register contents (stated explicitly: instance search does not
find it inside nested products). -/
instance instDecEqOutReg {M l k : ℕ} : DecidableEq (OutReg M l k) := Fintype.decidablePiFintype

/-- The bijection of `Q × R` of the `HaO`/`Output` gate: `|x, u, w⟩ |R⟩ ↦ |x, u, w⟩ |R ⊕ (x, u)⟩`
(entry `x` of `R` is xored with `u`), the identity on ill-formed queries. -/
def writeEquiv (p : Port Q (Tup M l) (Fin (2 ^ k))) : Q × OutReg M l k ≃ Q × OutReg M l k where
  toFun z := match p.e z.1 with
    | Sum.inl t => (z.1, Function.update z.2 t.1 (bxor (z.2 t.1) t.2.1))
    | Sum.inr _ => z
  invFun z := match p.e z.1 with
    | Sum.inl t => (z.1, Function.update z.2 t.1 (bxor (z.2 t.1) t.2.1))
    | Sum.inr _ => z
  left_inv z := by
    rcases z with ⟨q, R⟩
    rcases h : p.e q with t | t
    · simp only [h, Function.update_self, bxor, BitVec.ofFin_toFin, BitVec.xor_assoc,
        BitVec.xor_self, BitVec.xor_zero, BitVec.toFin_ofFin, Function.update_idem,
        Function.update_eq_self]
    · simp only [h]
  right_inv z := by
    rcases z with ⟨q, R⟩
    rcases h : p.e q with t | t
    · simp only [h, Function.update_self, bxor, BitVec.ofFin_toFin, BitVec.xor_assoc,
        BitVec.xor_self, BitVec.xor_zero, BitVec.toFin_ofFin, Function.update_idem,
        Function.update_eq_self]
    · simp only [h]

/-- One step on `Q × R`: channels and `PhO_H` act on `Q`, a `G`-query writes into `R`. -/
noncomputable def QStep.write (H : Fin M → Fin (2 ^ n)) :
    QStep Q M l n k → Matrix (Q × OutReg M l k) (Q × OutReg M l k) ℂ →
      Matrix (Q × OutReg M l k) (Q × OutReg M l k) ℂ
  | .chan Φ => Φ.applyLeft
  | .qH p => conj (Matrix.kronecker (p.phO H) 1)
  | .qG p => conj (permMat (writeEquiv p))

/-- Run a program with `PhO_H` and `HaO`/`Output` writes into `R`. -/
noncomputable def runWrite (H : Fin M → Fin (2 ^ n)) (prog : List (QStep Q M l n k))
    (ρ : Matrix (Q × OutReg M l k) (Q × OutReg M l k) ℂ) :
    Matrix (Q × OutReg M l k) (Q × OutReg M l k) ℂ :=
  prog.foldl (fun σ s => s.write H σ) ρ

/-! ### Quantum algorithms for ℓ-Nested Collision Finding -/

/-- A quantum query algorithm for `ℓ`-Nested Collision Finding (Definition 6.1) with
`H : [M] → [2^n]`, `G : [M]^ℓ → [2^{n₀}]`: a finite working register `Q` started in the basis
state `q0`, a program that may depend on the target `y` (the target is given to the algorithm),
and the final computational-basis measurement of `Q`, decoded into the two output tuples. -/
structure QAlg (M l n n0 : ℕ) where
  /-- the working register `XUW` -/
  Q : Type
  [fQ : Fintype Q]
  [dQ : DecidableEq Q]
  /-- the initial basis state -/
  q0 : Q
  /-- the program, given the target `y` -/
  prog : Fin (2 ^ n) → List (QStep Q M l n n0)
  /-- the output read from the final measurement -/
  out : Q → Tup M l × Tup M l

attribute [instance] QAlg.fQ QAlg.dQ

/-- The algorithm uses at most `S` qubits of space: `|Q| ≤ 2^S`. -/
def QAlg.SpaceAtMost {M l n n0 : ℕ} (A : QAlg M l n n0) (S : ℕ) : Prop :=
  Fintype.card A.Q ≤ 2 ^ S

/-- The algorithm makes at most `T` oracle queries (to `H` and `G` together), for every target. -/
def QAlg.QueriesAtMost {M l n n0 : ℕ} (A : QAlg M l n n0) (T : ℕ) : Prop :=
  ∀ y, numQ (A.prog y) ≤ T

/-- The algorithm makes between `a` and `b` oracle queries for every target. -/
def QAlg.QueriesBetween {M l n n0 : ℕ} (A : QAlg M l n n0) (a b : ℝ) : Prop :=
  ∀ y, a ≤ (numQ (A.prog y) : ℝ) ∧ (numQ (A.prog y) : ℝ) ≤ b

/-- Success probability in `ℓ`-Nested Collision Finding (Definition 6.1): over uniformly random
`H : [M] → [2^n]`, `G : [M]^ℓ → [2^{n₀}]`, the target `y ← 𝒟` and the final measurement, the
output is a solution. -/
noncomputable def QAlg.success {M l n n0 : ℕ} [NeZero (2 ^ n)] (A : QAlg M l n n0)
    (D : Fin (2 ^ n) → ℝ) : ℝ :=
  ∑ y, D y * avg (fun HG : (Fin M → Fin (2 ^ n)) × (Tup M l → Fin (2 ^ n0)) =>
    probIn (runStd HG.1 HG.2 (A.prog y) (proj (ket A.q0)))
      (fun q => IsNestedSolution HG.1 HG.2 y (A.out q)))

/-! ### Classical programs -/

/-- One step of a classical query program on the state set `σ`: a randomized transition
(`K s s'` is the probability of moving from `s` to `s'`), a query to `H : [M] → [N]` at the
address `addr s` whose answer is stored by `upd`, or a query to `G : [M]^ℓ → [N₀]`. -/
inductive CStep (σ : Type) (M N l N0 : ℕ) : Type
  | rand (K : σ → σ → ℝ)
  | qH (addr : σ → Fin M) (upd : σ → Fin N → σ)
  | qG (addr : σ → Tup M l) (upd : σ → Fin N0 → σ)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {N N0 : ℕ}

/-- The randomized transitions are stochastic matrices. -/
def CStep.WellFormed : CStep σ M N l N0 → Prop
  | .rand K => (∀ s s', 0 ≤ K s s') ∧ ∀ s, ∑ s', K s s' = 1
  | _ => True

/-- Is the step a query? -/
def CStep.isQuery : CStep σ M N l N0 → Bool
  | .rand _ => false
  | _ => true

/-- Number of oracle queries of a classical program. -/
def cNumQ (prog : List (CStep σ M N l N0)) : ℕ := (prog.filter CStep.isQuery).length

/-- One classical step acting on a probability vector over states. -/
noncomputable def CStep.act (H : Fin M → Fin N) (G : Tup M l → Fin N0) :
    CStep σ M N l N0 → (σ → ℝ) → (σ → ℝ)
  | .rand K, d => fun s' => ∑ s, d s * K s s'
  | .qH addr upd, d => fun s' => ∑ s, if upd s (H (addr s)) = s' then d s else 0
  | .qG addr upd, d => fun s' => ∑ s, if upd s (G (addr s)) = s' then d s else 0

/-- Run a classical program from the distribution `d`. -/
noncomputable def cRun (H : Fin M → Fin N) (G : Tup M l → Fin N0)
    (prog : List (CStep σ M N l N0)) (d : σ → ℝ) : σ → ℝ :=
  prog.foldl (fun e s => s.act H G e) d

/-- A classical query algorithm for `ℓ`-Nested Collision Finding: a finite state set started in
`s0`, a program depending on the target, and the output decoded from the final state. -/
structure CAlg (M N l N0 : ℕ) where
  /-- the state set (memory contents between steps) -/
  σ : Type
  [fσ : Fintype σ]
  [dσ : DecidableEq σ]
  /-- the initial state -/
  s0 : σ
  /-- the program, given the target `y` -/
  prog : Fin N → List (CStep σ M N l N0)
  /-- every randomized transition is stochastic -/
  wf : ∀ y, ∀ s ∈ prog y, s.WellFormed
  /-- the output read from the final state -/
  out : σ → Tup M l × Tup M l

attribute [instance] CAlg.fσ CAlg.dσ

/-- Space at most `S` bits: at most `2^S` states. -/
def CAlg.SpaceAtMost {M N l N0 : ℕ} (A : CAlg M N l N0) (S : ℕ) : Prop :=
  Fintype.card A.σ ≤ 2 ^ S

/-- At most `T` oracle queries, for every target. -/
def CAlg.QueriesAtMost {M N l N0 : ℕ} (A : CAlg M N l N0) (T : ℕ) : Prop :=
  ∀ y, cNumQ (A.prog y) ≤ T

/-- Between `a` and `b` oracle queries, for every target. -/
def CAlg.QueriesBetween {M N l N0 : ℕ} (A : CAlg M N l N0) (a b : ℝ) : Prop :=
  ∀ y, a ≤ (cNumQ (A.prog y) : ℝ) ∧ (cNumQ (A.prog y) : ℝ) ≤ b

/-- Success probability in `ℓ`-Nested Collision Finding (Definition 6.1), over uniform `H`, `G`,
`y ← 𝒟` and the algorithm's randomness. -/
noncomputable def CAlg.success {M N l N0 : ℕ} [NeZero N] (A : CAlg M N l N0) (D : Fin N → ℝ) :
    ℝ :=
  ∑ y, D y * avg (fun HG : (Fin M → Fin N) × (Tup M l → Fin N0) =>
    ∑ s, if IsNestedSolution HG.1 HG.2 y (A.out s) then
      cRun HG.1 HG.2 (A.prog y) (fun s' => if s' = A.s0 then 1 else 0) s else 0)

/-! ### Classical algorithms with the FLIP write-only memory (Section 9.1) -/

/-- One step on (state, FLIP memory): randomized transitions and `H`-queries act on the state; a
`G`-query at the tuple `t` is the `FLIP(t)` call: it flips the memory bit of `t` and returns the
value `g(t)` (lazily sampled once, i.e. a uniformly random function `g`, p. 52). -/
noncomputable def CStep.actFlip (H : Fin M → Fin N) (g : Tup M l → Fin N0) :
    CStep σ M N l N0 → (σ × (Tup M l → Bool) → ℝ) → (σ × (Tup M l → Bool) → ℝ)
  | .rand K, d => fun z => ∑ s, d (s, z.2) * K s z.1
  | .qH addr upd, d => fun z => ∑ s, if upd s (H (addr s)) = z.1 then d (s, z.2) else 0
  | .qG addr upd, d => fun z => ∑ s, ∑ m : Tup M l → Bool,
      if upd s (g (addr s)) = z.1 ∧ Function.update m (addr s) (!m (addr s)) = z.2 then
        d (s, m) else 0

/-- Run a classical program with the FLIP memory. -/
noncomputable def cRunFlip (H : Fin M → Fin N) (g : Tup M l → Fin N0)
    (prog : List (CStep σ M N l N0)) (d : σ × (Tup M l → Bool) → ℝ) :
    σ × (Tup M l → Bool) → ℝ :=
  prog.foldl (fun e s => s.actFlip H g e) d

/-- The number of `ℓ`-tuples with the same sum found, read from the FLIP memory `m` (p. 52):
the algorithm finds `K` tuples with the same sum iff all (valid) tuples whose bit is `1` have one
common sum and there are at least `K` of them; this is the largest such `K` (`0` otherwise). -/
noncomputable def foundSameSum [NeZero N] (H : Fin M → Fin N) (m : Tup M l → Bool) : ℕ := by
  classical
  exact if ∃ y : Fin N, ∀ t : Tup M l, IsValid t → m t = true → tupleSum H t = y then
    (Finset.univ.filter fun t : Tup M l => IsValid t ∧ m t = true).card else 0

/-- A classical algorithm in the FLIP model (Theorem 9.1): no target, no output tuple pair; its
output is the FLIP memory. -/
structure FlipAlg (M N l N0 : ℕ) where
  /-- the state set -/
  σ : Type
  [fσ : Fintype σ]
  [dσ : DecidableEq σ]
  /-- the initial state -/
  s0 : σ
  /-- the program -/
  prog : List (CStep σ M N l N0)
  /-- randomized transitions are stochastic -/
  wf : ∀ s ∈ prog, s.WellFormed

attribute [instance] FlipAlg.fσ FlipAlg.dσ

/-- The expected number of `ℓ`-tuples with the same sum found, over uniform `H`, `g` and the
algorithm's randomness (Theorem 9.1). -/
noncomputable def FlipAlg.expectedFound {M N l N0 : ℕ} [NeZero N] (A : FlipAlg M N l N0) : ℝ :=
  avg (fun Hg : (Fin M → Fin N) × (Tup M l → Fin N0) =>
    ∑ z, cRunFlip Hg.1 Hg.2 A.prog
      (fun z' => if z' = (A.s0, fun _ => false) then 1 else 0) z * (foundSameSum Hg.1 z.2 : ℝ))

/-! ### Classical query algorithms with unbounded memory (Section 7.1) -/

/-- A classical algorithm making at most `T` queries to `H : [M] → [N]` with unbounded memory
(Theorems 7.1, 7.3): a random seed `ω ∈ Ω` with distribution `μ`; the `t`-th query point is a
function of the seed and of the answers received so far; the output is a set of `ℓ`-tuples,
a function of the seed and of all answers. -/
structure HQueryAlg (M N l T : ℕ) where
  /-- seeds -/
  Ω : Type
  [fΩ : Fintype Ω]
  /-- seed distribution -/
  μ : Ω → ℝ
  hμ : IsDistribution μ
  /-- the `t`-th query, given the previous answers -/
  query : Ω → (t : Fin T) → (Fin t → Fin N) → Fin M
  /-- the output set of tuples -/
  out : Ω → (Fin T → Fin N) → Finset (Tup M l)

attribute [instance] HQueryAlg.fΩ

/-- The answers `a₀, …, a_{T-1}` received by a deterministic run with seed `ω`. -/
noncomputable def HQueryAlg.answers {M N l T : ℕ} [NeZero N] (A : HQueryAlg M N l T) (H : Fin M → Fin N) (ω : A.Ω) :
    Fin T → Fin N :=
  fun t => Nat.strongRecOn (motive := fun _ => Fin N) t.val
    (fun s ih => if hs : s < T then
      H (A.query ω ⟨s, hs⟩ (fun j => ih j.val j.isLt)) else 0)

/-- The queried points of a run. -/
noncomputable def HQueryAlg.queried {M N l T : ℕ} [NeZero N] (A : HQueryAlg M N l T) (H : Fin M → Fin N) (ω : A.Ω) :
    Finset (Fin M) :=
  Finset.univ.image fun t : Fin T =>
    A.query ω t (fun j => A.answers H ω ⟨j.val, lt_trans j.isLt t.isLt⟩)

/-- The number of valid `ℓ`-tuples of sum `y` in a set of tuples. -/
def countSumIn {M N l : ℕ} [NeZero N] (H : Fin M → Fin N) (s : Finset (Tup M l)) (y : Fin N) :
    ℕ :=
  (s.filter fun t => IsValid t ∧ tupleSum H t = y).card

end NestedCollisionTS


