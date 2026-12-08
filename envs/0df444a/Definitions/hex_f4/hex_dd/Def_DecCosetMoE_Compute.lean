-- Prove2me | Definitions.hex_f4.hex_dd.Def_DecCosetMoE_Compute
-- name    : DecCosetMoE_Compute
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:57.760143+00:00
-- url     : https://prove2.me/theorems/f4dd8e22-43e1-58cb-8ef5-d505785915b5
-- title:
--   The computational model: uniform QPT algorithms as generated oracle circuits, split adversaries, negligible and inverse-polynomial functions, finite distributions
-- statement:
--   A **QPT algorithm** is a polynomial-time classical generator mapping the classical input (always containing $1^\lambda$) to the description of a program: an oracle circuit over a gate set $G$ together with a split of its output wires into a measured classical output, a register $R_1$ and a register $R_2$. Its semantics relative to an oracle $O$ is the published oracle-circuit channel; an algorithm without oracle uses the all-zero oracle. $\mathrm{runSplit}$ returns, for each classical outcome $y$, the subnormalized joint state of $R_1\otimes R_2$; $\mathrm{povm}$ is the POVM element of an event on the classical output acting on an $n$-qubit input register. A register of the wrong size is fitted to the input wires ($|0\rangle$ padding or partial trace), and a string describing no program gives the empty output, so every algorithm is a trace-preserving instrument. A stateful adversary $(A,B,C)$ is three QPT algorithms; $B$ and $C$ act only on $R_1$, resp. $R_2$, with classical input their challenge and $A$'s classical output. IsStdGateSet: universal and containing $H$ and $T$ exactly.
--
--   Asymptotics: $p\le\mathrm{base}+\mathrm{negl}$ (NegBound), $|f|\le\mathrm{negl}$ (IsNegl), inverse polynomials $\gamma(\lambda)=1/(p(\lambda)+1)$, polynomially bounded, $\omega(\log\lambda)$. Finitely supported distributions on strings, the output distribution of a PPT algorithm, uniform distributions, and the distinguishing distance of an algorithm's output from a distribution.
--
--   **Formalization Note** This is the standard model "uniform polynomial-size quantum circuits"; the paper takes QPT from [Gol01, NC10] without fixing a model (a declared reading).
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, §3.1 pp. 21–22

import Mathlib
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_26.hex_75.Def_QAlgorithms_ClassicalUnaryInput
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_51.hex_a7.Def_QAdvFew_PoQOracle_Negligible
import Definitions.hex_74.hex_a0.Def_QiOPoQ_pair
import Definitions.hex_1b.hex_c7.Def_QiOPoQ_UPPT
import Definitions.hex_d6.hex_17.Def_QiOPoQ_Supplement_OCirc
import Definitions.hex_ba.hex_3b.Def_QiOPoQ_Supplement_ochan
import Definitions.hex_66.hex_4a.Def_QiOPoQ_Supplement_IsUniversal
import Definitions.hex_2f.hex_54.Def_DecCosetMoE_Quantum

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-! # The computational model: uniform QPT algorithms, stateful split adversaries, negligible
functions

arXiv:2608.18841v2, §3.1 (pp. 21–22): "We write QPT to mean quantum polynomial time and PPT to
mean probabilistic (classical) polynomial time … All of these are polynomial in the security
parameter λ … Adversaries are stateful uniform QPT … All algorithms of a cryptographic scheme are
uniform (stateless) PPT or QPT"; "All adversaries always have quantum access to all of the
oracles"; negligible functions (p. 21).

**Model.** A quantum algorithm is a *uniform* family of quantum circuits: one classical
polynomial-time machine (the published `PolyTimeComputable`, Mathlib's `TM2ComputableInPolyTime`)
maps the classical input `x` (always containing `1^λ`) to the description of a *program*: an oracle
circuit over a fixed gate set `G` (published `QiOPoQ.Supplement.OCirc`, semantics `ochan`
relative to a classical oracle `O : Str → Bool`; the query gate is `|q⟩|t⟩ ↦ |q⟩|t ⊕ O(q)⟩`),
together with a split of its output wires into a measured classical output (first `ncl` wires),
a first quantum output register `R1` (next `n1` wires) and a second quantum output register `R2`
(the remaining output wires). The classical input is hard-wired by the generator; the quantum
input is loaded on the input wires. An algorithm without oracle access runs with the all-zero
oracle, on which query gates act as the identity. Because the generator runs in polynomial time,
the circuit has polynomial size in `|x|`, hence in `λ`.

A stateful adversary `(A, B, C)` is three such algorithms: `A` outputs a classical string and the
registers `R1` (for `B`) and `R2` (for `C`); `B` and `C` then act on their registers only (no
communication after the split), with classical input their challenge (and `A`'s classical
output, which `A` could equally copy into the registers).

**Totality.** A register of the wrong size is fitted to the program's input wires: missing
qubits are `|0⟩`, surplus qubits are discarded (`fit`). A string that describes no program
gives the empty classical output. So every algorithm is a trace-preserving instrument and every
measurement a POVM; no ill-formed run gives an adversary a degenerate value. -/

/-- `n`-bit strings, the computational basis of `n` qubits. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- Bit `j` of a basis string (`false` beyond its length). -/
def bitAt {w : ℕ} (y : Bits w) (j : ℕ) : Bool := if h : j < w then y ⟨j, h⟩ else false

/-- A gate set contains the Hadamard gate and the `T` gate exactly (besides the designated `I`,
`X`, `CNOT` of the published `GateSet`), and is universal in the sense of the published
`QiOPoQ.Supplement.IsUniversal` (dense, with polynomial-time computable entries, so gate entries
carry no advice). Clifford+T is such a gate set. -/
def IsStdGateSet (G : GateSet) : Prop :=
  IsUniversal G ∧
    (∃ i : Fin G.k, G.arity i = 1 ∧ ∀ y y', G.mat i y y' =
      (if bitAt y 0 && bitAt y' 0 then -1 else 1) / (Real.sqrt 2 : ℂ)) ∧
    (∃ i : Fin G.k, G.arity i = 1 ∧ ∀ y y', G.mat i y y' =
      if bitAt y 0 = bitAt y' 0 then
        (if bitAt y 0 then Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) else 1) else 0)

/-! ### Registers and states -/

/-- A (possibly subnormalized) operator on a register of `n` qubits. -/
structure QSt where
  /-- Number of qubits. -/
  n : ℕ
  /-- The operator. -/
  mat : Matrix (Bits n) (Bits n) ℂ

/-- A (possibly subnormalized) operator on two registers `R1 ⊗ R2` of `n1` and `n2` qubits. -/
structure BiSt where
  /-- Qubits of `R1`. -/
  n1 : ℕ
  /-- Qubits of `R2`. -/
  n2 : ℕ
  /-- The operator. -/
  mat : Matrix (Bits n1 × Bits n2) (Bits n1 × Bits n2) ℂ

/-- The empty register (no quantum input): the `0`-qubit state `1`. -/
def QSt.unit : QSt := ⟨0, 1⟩

open Classical in
/-- A classical string loaded as a computational-basis state `|s⟩⟨s|`. -/
def basisSt (s : Str) : QSt := ⟨s.length, Matrix.single (fun i => s.get i) (fun i => s.get i) 1⟩

/-- The tensor product `ρ ⊗ σ` of two registers (the qubits of `ρ` first). -/
def QSt.tensor (ρ σ : QSt) : QSt :=
  ⟨ρ.n + σ.n, Matrix.of fun a a' =>
    ρ.mat (fun i => a (Fin.castAdd σ.n i)) (fun i => a' (Fin.castAdd σ.n i)) *
      σ.mat (fun j => a (Fin.natAdd ρ.n j)) (fun j => a' (Fin.natAdd ρ.n j))⟩

/-- The operator of register `R1` of a bipartite state, `Tr_{R2} σ`. -/
def BiSt.lmat (σ : BiSt) : Matrix (Bits σ.n1) (Bits σ.n1) ℂ :=
  Matrix.of fun a a' => ∑ b, σ.mat (a, b) (a', b)

/-- The register `R1` of a bipartite state, `Tr_{R2}`. -/
def BiSt.left (σ : BiSt) : QSt := ⟨σ.n1, σ.lmat⟩

/-- The register `R2` of a bipartite state, `Tr_{R1}`. -/
def BiSt.right (σ : BiSt) : QSt :=
  ⟨σ.n2, Matrix.of fun b b' => ∑ a, σ.mat (a, b) (a, b')⟩

/-- The total weight `Re Tr σ` of a bipartite (subnormalized) state. -/
def BiSt.tr (σ : BiSt) : ℝ := reTr σ.mat

open Classical in
/-- **Fitting an `n`-qubit register to `m` input wires**: qubit `i` goes to wire `i`; if `n < m`
the remaining wires are `|0⟩`, if `n > m` the surplus qubits are traced out. -/
def fit {n m : ℕ} (ρ : Matrix (Bits n) (Bits n) ℂ) : Matrix (Bits m) (Bits m) ℂ :=
  Matrix.of fun b b' => ∑ a : Bits n, ∑ a' : Bits n,
    if (∀ i : Fin n, ∀ j : Fin m, i.val = j.val → a i = b j ∧ a' i = b' j) ∧
        (∀ i : Fin n, m ≤ i.val → a i = a' i) ∧
        (∀ j : Fin m, n ≤ j.val → b j = false ∧ b' j = false)
    then ρ a a' else 0

/-! ### Programs and uniform quantum algorithms -/

/-- **A program**: an oracle circuit over `G` with the split of its output wires — the first
`ncl` output wires are measured (classical output), the next `n1` form `R1`, the rest `R2`. -/
structure Prog (G : GateSet) where
  /-- The circuit. -/
  C : OCirc G
  /-- Number of classical output wires. -/
  ncl : ℕ
  /-- Number of wires of `R1`. -/
  n1 : ℕ

variable {G : GateSet}

/-- Number of output wires. -/
def Prog.L (P : Prog G) : ℕ := P.C.out.length
/-- Classical output length (truncated to the output register). -/
def Prog.k (P : Prog G) : ℕ := min P.ncl P.L
/-- Size of `R1`. -/
def Prog.r1 (P : Prog G) : ℕ := min P.n1 (P.L - P.k)
/-- Size of `R2`. -/
def Prog.r2 (P : Prog G) : ℕ := P.L - P.k - P.r1

theorem Prog.L_eq (P : Prog G) : P.L = P.k + P.r1 + P.r2 := by
  simp only [Prog.k, Prog.r1, Prog.r2]; omega

/-- Concatenation of three basis strings `y ∥ a ∥ b` along `L = k + r1 + r2`. -/
def join3 {k r1 r2 L : ℕ} (hL : L = k + r1 + r2) (y : Bits k) (a : Bits r1) (b : Bits r2) :
    Bits L :=
  fun i => if h1 : i.val < k then y ⟨i.val, h1⟩
    else if h2 : i.val < k + r1 then a ⟨i.val - k, by omega⟩
    else b ⟨i.val - k - r1, by have := i.isLt; omega⟩

/-- **The run of a program** relative to the oracle `O` on the input register `ρ` (fitted to its
input wires): the subnormalized state of `R1 ⊗ R2` jointly with the classical outcome `y` of the
measured wires (the block of `ochan O C (ρ)` at `y`). -/
def Prog.run (P : Prog G) (O : Str → Bool) (ρ : QSt) (y : Bits P.k) :
    Matrix (Bits P.r1 × Bits P.r2) (Bits P.r1 × Bits P.r2) ℂ :=
  let σ := ochan O P.C (fit ρ.mat)
  Matrix.of fun a b => σ (join3 P.L_eq y a.1 a.2) (join3 P.L_eq y b.1 b.2)

/-- The classical description of a program: the published oracle-circuit code and the two
split sizes, as a tuple. -/
def encProg (P : Prog G) : Str := tup [oEncCirc P.C, encNat P.ncl, encNat P.n1]

open Classical in
/-- Decoding of program descriptions (`none` if the string describes no program). -/
def decProg (G : GateSet) (s : Str) : Option (Prog G) :=
  if h : ∃ P : Prog G, encProg P = s then some h.choose else none

/-- **A uniform QPT algorithm** (QPT in the sense of §3.1): a classical polynomial-time
generator mapping the classical input to the description of the program that is run. -/
structure QAlg (G : GateSet) where
  /-- The generator `x ↦ ⟨program⟩`. -/
  gen : Str → Str
  /-- It runs in polynomial time. -/
  gen_poly : PolyTimeComputable gen

/-- **Running a QPT algorithm** on classical input `x` and quantum input `ρ`, relative to the
oracle `O`, in continuation form: `Σ_y f(y, σ_y)` over the classical outcomes `y`, where `σ_y` is
the subnormalized joint state of `R1 ⊗ R2` with outcome `y` (`f` is used linearly in `σ_y`, so
this is the expectation of `f` over the run). A string describing no program gives the empty
outcome with empty registers. -/
def QAlg.runSplit {β : Type} [AddCommMonoid β] (A : QAlg G) (O : Str → Bool) (x : Str)
    (ρ : QSt) (f : Str → BiSt → β) : β :=
  match decProg G (A.gen x) with
  | some P => ∑ y : Bits P.k, f (List.ofFn y) ⟨P.r1, P.r2, P.run O ρ y⟩
  | none => f [] ⟨0, 0, Matrix.of fun _ _ => ρ.mat.trace⟩

/-- The predicate `p` holds of every (outcome, post-measurement state) pair of a run. -/
def QAlg.allSplit (A : QAlg G) (O : Str → Bool) (x : Str) (ρ : QSt) (p : Str → BiSt → Prop) :
    Prop :=
  match decProg G (A.gen x) with
  | some P => ∀ y : Bits P.k, p (List.ofFn y) ⟨P.r1, P.r2, P.run O ρ y⟩
  | none => p [] ⟨0, 0, Matrix.of fun _ _ => ρ.mat.trace⟩

/-- `E[g(output)]` for an algorithm with classical input `x` and no quantum input. -/
def QAlg.expect (A : QAlg G) (O : Str → Bool) (x : Str) (g : Str → ℝ) : ℝ :=
  A.runSplit O x QSt.unit fun y σ => g y * σ.tr

open Classical in
/-- **The POVM element** of the event `E` on the classical output of `A` (input `x`, oracle `O`),
as an operator on an `n`-qubit input register: `Tr[M ρ] = Pr[E(A(x, ρ))]`. -/
def QAlg.povm (A : QAlg G) (O : Str → Bool) (x : Str) (n : ℕ) (E : Str → Prop) :
    Matrix (Bits n) (Bits n) ℂ :=
  Matrix.of fun a' a =>
    A.runSplit O x ⟨n, Matrix.single a a' 1⟩ fun y σ => if E y then σ.mat.trace else 0

/-- Acceptance probability `Re Tr[(M_B ⊗ M_C) σ]` of two local measurements, given as operators on
registers of every size, on the two registers of `σ`. -/
def jointAcc (σ : BiSt) (MB MC : (n : ℕ) → Matrix (Bits n) (Bits n) ℂ) : ℝ :=
  reTr ((MB σ.n1 ⊗ₖ MC σ.n2) * σ.mat)

/-- The all-zero oracle (no oracle access). -/
def noO : Str → Bool := fun _ => false

/-- The bit `b` as a one-bit output string. -/
def bstr (b : Bool) : Str := [b]

/-- The `j`-th component of a tuple-encoded string (`[]` if absent or not a tuple). -/
def comp (s : Str) (j : ℕ) : Str := ((untuple s).getD []).getD j []

/-! ### Asymptotics -/

/-- `p(λ) ≤ base(λ) + negl(λ)` for some negligible function (the published `Negligible`:
nonnegative and eventually below `λ^{−c}` for every `c > 0`; §3.1, p. 21, with `1/n^c` read as
`λ^{−c}`). -/
def NegBound (p base : ℕ → ℝ) : Prop :=
  ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam, p lam ≤ base lam + μ lam

/-- `|f(λ)| ≤ negl(λ)`. -/
def IsNegl (f : ℕ → ℝ) : Prop := ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam, |f lam| ≤ μ lam

/-- `γ` is an inverse polynomial: `γ(λ) = 1/(p(λ) + 1)` for a polynomial `p` with natural
coefficients (so `γ : ℕ → (0, 1]`). -/
def IsInvPoly (γ : ℕ → ℝ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ lam, γ lam = 1 / (((p.eval lam : ℕ) : ℝ) + 1)

/-- `f` is polynomially bounded. -/
def PolyBounded (f : ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ lam, f lam ≤ p.eval lam

/-- `f ∈ ω(log λ)` (superlogarithmic, §3.1, p. 21). -/
def SuperLog (f : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ lam : ℕ in Filter.atTop, c * Real.log lam ≤ f lam

/-- A real function is in `ω(log λ)`. -/
def SuperLogR (f : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ lam : ℕ in Filter.atTop, c * Real.log lam ≤ f lam

/-! ### Classical distributions -/

/-- A finitely supported distribution (weighting) on strings. -/
abbrev FDist := Str →₀ ℝ

/-- `E_{s ← d}[g(s)]`. -/
def FDist.exp (d : FDist) (g : Str → ℝ) : ℝ := d.sum fun s p => p * g s

/-- A probability distribution: nonnegative weights summing to one. -/
def FDist.IsProb (d : FDist) : Prop := (∀ s, 0 ≤ d s) ∧ d.sum (fun _ p => p) = 1

/-- The output distribution of a classical PPT algorithm (published `UPPT`) on input `x`: the
image of the uniform coins. -/
def pptDist (M : UPPT) (x : Str) : FDist :=
  ∑ r : Bits (M.coins.eval x.length),
    Finsupp.single (M.run (pair x (List.ofFn r))) (1 / (2 : ℝ) ^ (M.coins.eval x.length))

/-- The uniform distribution on a finite set of strings. -/
def unifF (s : Finset Str) : FDist := ∑ x ∈ s, Finsupp.single x (1 / (s.card : ℝ))

/-- The uniform distribution on `{0,1}^m`. -/
def unifBits (m : ℕ) : FDist :=
  ∑ r : Bits m, Finsupp.single (List.ofFn r) (1 / (2 : ℝ) ^ m)

/-- An algorithm with classical input `x` and no quantum input has output distribution within
`ε` of `d` (in the distinguishing distance over `[0,1]`-valued tests). -/
def QAlg.CloseTo (A : QAlg G) (O : Str → Bool) (x : Str) (d : FDist) (ε : ℝ) : Prop :=
  ∀ g : Str → ℝ, (∀ s, 0 ≤ g s ∧ g s ≤ 1) → |A.expect O x g - d.exp g| ≤ ε

end DecCosetMoE


