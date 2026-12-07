-- Prove2me | Definitions.hex_84.hex_9d.Def_ObfArbQC_Prelim_Compute
-- name    : ObfArbQC_Prelim_Compute
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:15.269184+00:00
-- url     : https://prove2.me/theorems/849df2fd-7022-5357-b29b-d5160677d360
-- title:
--   Quantum polynomial time, oracle programs, one-way functions, PRFs and PRPs over [d] (Definition 3.9)
-- statement:
--   The computational layer. A quantum algorithm is a circuit over the fixed universal gate set Clifford+T ($H,S,T,X,\mathrm{CNOT}$) on $w$ qubits, with **ports**: a query to port $p$ applies that port's oracle (or its inverse) to chosen wires. Inputs sit on the first wires, the other wires start in $|0\rangle$, outputs are read from the first wires and the rest is traced out. Semantics are on density operators, so a port may be any superoperator, possibly acting also on an oracle **memory** register.
--
--   1. An algorithm of a scheme is **uniform QPT**: a classical polynomial-time machine maps its classical input to the code of the circuit (so the circuit has polynomial size). An **adversary** is a non-uniform family of polynomial-size circuits. **Negligible** is the published notion.
--   2. A classical function $f:\{0,1\}^a\to\{0,1\}^b$ is queried quantumly through $|x,y\rangle\mapsto|x,y\oplus f(x)\rangle$.
--   3. A **post-quantum one-way function** is polynomial-time computable and every polynomial-size quantum inverter succeeds with negligible probability on $f(x)$, $x\leftarrow\{0,1\}^\lambda$.
--   4. A **post-quantum PRF** with input and output lengths $\ell_{\mathrm{in}}(\lambda),\ell_{\mathrm{out}}(\lambda)$ is polynomial-time computable, and no polynomial-size adversary with quantum queries distinguishes $\mathsf{PRF}(k,\cdot)$, $k\leftarrow\{0,1\}^\lambda$, from a uniformly random function with more than negligible advantage. PRFs exist if they exist for all polynomially bounded lengths.
--   5. **Definition 3.9.** A **post-quantum pseudorandom permutation over $[d]$**, $d=d(\lambda)$, is a pair of efficient deterministic algorithms $\mathsf{PRP},\mathsf{PRP}^{-1}:\{0,1\}^\lambda\times[d]\to[d]$ such that $\mathsf{PRP}(k,\cdot)$ and $\mathsf{PRP}^{-1}(k,\cdot)$ are permutations of $[d]$ inverse to each other for every key, and for every QPT adversary with quantum queries
--   $$\Big|\Pr_{k\leftarrow\{0,1\}^\lambda}\big[\mathcal A^{\mathsf{PRP}(k,\cdot),\mathsf{PRP}^{-1}(k,\cdot)}(1^\lambda)=1\big]-\Pr\big[\mathcal A^{P,P^{-1}}(1^\lambda)=1\big]\Big|<\mathsf{negl}(\lambda),$$
--   with $P$ a uniformly random permutation of $[d]$.
--
--   **Formalization Note** Elements of $[d]$ are $\lceil\log_2 d\rceil$-bit strings; an oracle for a map on $[d]$ returns inputs outside $[d]$ unchanged. The PRP algorithms also receive the domain size $d(\lambda)$ in binary.
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Section 2, p. 11; Definition 3.9, p. 18; Lemma 3.12, p. 19 (PDF 11, 18-19)

import Mathlib
import Definitions.hex_50.hex_57.Def_ObfArbQC_Prelim_Quantum
import Definitions.hex_51.hex_a7.Def_QAdvFew_PoQOracle_Negligible

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity MeasureTheory

/-! # Quantum polynomial time, oracle programs and classical primitives

Huang, Tang, arXiv:2601.08969v2, Section 2 (p. 11: "negligible", "QPT"), Section 2.1 (p. 11:
quantum circuits), Definition 3.2 (p. 13), Definition 3.9 (p. 18), Lemma 3.12 (p. 19),
Definition 4.3 (p. 26).

**Programs.** A quantum algorithm is a circuit over the fixed universal gate set Clifford+T
(published `QAlgorithms.Complexity.Instr`: `H, S, T, X, CNOT`) on `w` qubits, with *ports*: a query
to port `p` applies the oracle of port `p` (or its inverse) to `ar p` chosen wires. Measurements
are deferred (a final measurement of the output wires). Inputs are placed on the first wires, all
other wires start in `|0⟩`; outputs are read from the first wires, the others are traced out.
Semantics are on density matrices, so an oracle may be any superoperator, and it may act on a
**memory** register of `s` qubits held by the oracle (a stateful interactive machine).

**Efficiency.** An algorithm of the scheme (obfuscator, evaluator, simulator, …) is *uniform QPT*:
a polynomial-time classical machine (published `PolyTimeComputable`) maps the classical input to
the code of the circuit; since the code lists every wire and gate, the circuit has polynomial
size. An *adversary* is a non-uniform family of polynomial-size circuits. -/

/-- An instruction of an oracle quantum circuit on `w` wires with `k` ports of arities `ar`:
a Clifford+T gate, or a query to port `p` (to its inverse if `inv`) on the distinct wires `ws`. -/
inductive QInstr (k : ℕ) (ar : Fin k → ℕ) (w : ℕ) where
  | gate (g : Instr w)
  | query (p : Fin k) (inv : Bool) (ws : Fin (ar p) → Fin w) (hws : Function.Injective ws)

/-- The computational basis vector `|z⟩` as an amplitude vector. -/
def bvec {n : ℕ} (z : Bits n) : QState n := fun y => if y = z then 1 else 0

/-- The matrix of a Clifford+T gate (columns are the images of basis vectors). -/
def gateMat {w : ℕ} (g : Instr w) : QOp w := fun y z => g.apply (bvec z) y

/-- A superoperator `Λ` on the wires `ws` of an `N`-qubit register, the identity on the other
wires: `(Λ ⊗ id)(X)` (for injective `ws`). -/
def applyOn {q N : ℕ} (Λ : Superop (Bits q) (Bits q)) (ws : Fin q → Fin N) :
    Superop (Bits N) (Bits N) :=
  fun X y y' =>
    Λ (fun u u' => X (Function.extend ws u y) (Function.extend ws u' y')) (y ∘ ws) (y' ∘ ws)

/-- Place an operator on the wires `f` of an `N`-qubit register, all other wires in `|0⟩`. -/
def embedVia {k N : ℕ} (f : Fin k → Fin N) (ρ : QOp k) : QOp N :=
  fun z z' =>
    if ∀ i : Fin N, i ∉ Set.range f → z i = false ∧ z' i = false then ρ (z ∘ f) (z' ∘ f) else 0

/-- The partial trace keeping the wires `f` (for injective `f`). -/
def traceVia {k N : ℕ} (f : Fin k → Fin N) (σ : QOp N) : QOp k :=
  fun u u' => ∑ r : Bits N,
    if ∀ j, r (f j) = false then σ (Function.extend f u r) (Function.extend f u' r) else 0

/-- The action of an instruction on circuit wires ⊗ an `s`-qubit oracle memory (the last `s`
wires): gates act on the circuit wires, a query to port `p` applies the port's superoperator to the
query wires together with the memory. -/
def QInstr.act {k : ℕ} {ar : Fin k → ℕ} {w : ℕ} (s : ℕ)
    (Λ : (p : Fin k) → Bool → Superop (Bits (ar p + s)) (Bits (ar p + s))) :
    QInstr k ar w → Superop (Bits (w + s)) (Bits (w + s))
  | .gate g => applyOn (conjBy (gateMat g)) (Fin.castAdd s)
  | .query p inv ws _ => applyOn (Λ p inv) (Fin.append (Fin.castAdd s ∘ ws) (Fin.natAdd w))

/-- The code of an instruction. -/
def QInstr.enc {k : ℕ} {ar : Fin k → ℕ} {w : ℕ} : QInstr k ar w → Str
  | .gate g => encNat 0 ++ encInstr g
  | .query p inv ws _ =>
      encNat 1 ++ encNat (p : ℕ) ++ [inv] ++ encNat (ar p) ++
        (List.ofFn fun j => encNat (ws j : ℕ)).flatten

/-- An **oracle program** with `k` ports of arities `ar`, an `i`-qubit input and an `o`-qubit
output: a circuit on `w ≥ i, o` wires. -/
structure Prog (k : ℕ) (ar : Fin k → ℕ) (i o : ℕ) where
  w : ℕ
  hi : i ≤ w
  ho : o ≤ w
  instrs : List (QInstr k ar w)

namespace Prog

variable {k : ℕ} {ar : Fin k → ℕ} {i o : ℕ}

/-- Running the circuit on circuit wires ⊗ oracle memory. -/
def runJ (P : Prog k ar i o) (s : ℕ)
    (Λ : (p : Fin k) → Bool → Superop (Bits (ar p + s)) (Bits (ar p + s))) :
    Superop (Bits (P.w + s)) (Bits (P.w + s)) :=
  fun X => P.instrs.foldl (fun Y g => g.act s Λ Y) X

/-- The input wires (the first `i` circuit wires) and the memory wires. -/
def inWires (P : Prog k ar i o) (s : ℕ) : Fin (i + s) → Fin (P.w + s) :=
  Fin.append (Fin.castAdd s ∘ Fin.castLE P.hi) (Fin.natAdd P.w)

/-- The output wires (the first `o` circuit wires) and the memory wires. -/
def outWires (P : Prog k ar i o) (s : ℕ) : Fin (o + s) → Fin (P.w + s) :=
  Fin.append (Fin.castAdd s ∘ Fin.castLE P.ho) (Fin.natAdd P.w)

/-- The channel computed by the program together with a stateful oracle with `s`-qubit memory:
input ⊗ memory ↦ output ⊗ memory (ancillas start in `|0⟩` and are traced out at the end). -/
def chanJ (P : Prog k ar i o) (s : ℕ)
    (Λ : (p : Fin k) → Bool → Superop (Bits (ar p + s)) (Bits (ar p + s))) :
    Superop (Bits (i + s)) (Bits (o + s)) :=
  fun ρ => traceVia (P.outWires s) (P.runJ s Λ (embedVia (P.inWires s) ρ))

/-- The channel computed by the program with stateless oracles `Λ`. -/
def chan (P : Prog k ar i o) (Λ : (p : Fin k) → Bool → Superop (Bits (ar p)) (Bits (ar p))) :
    Superop (Bits i) (Bits o) :=
  P.chanJ 0 Λ

/-- The code of a program: wire count, input and output sizes, instructions. -/
def enc (P : Prog k ar i o) : Str :=
  encNat P.w ++ encNat i ++ encNat o ++ encStr (P.instrs.map QInstr.enc)

/-- The size of a program: wires plus instructions. -/
def size (P : Prog k ar i o) : ℕ := P.w + P.instrs.length

end Prog

/-- No ports. -/
def noPorts : Fin 0 → ℕ := fun p => p.elim0

/-- The oracle interpretation for a program without ports. -/
def noOracle (s : ℕ) : (p : Fin 0) → Bool → Superop (Bits (noPorts p + s)) (Bits (noPorts p + s)) :=
  fun p => p.elim0

/-- `Pr[outcome 1]` when the single output qubit is measured. -/
def probOne (σ : QOp 1) : ℝ := (σ (fun _ => true) (fun _ => true)).re

/-- A unitary oracle port: forward queries apply `U`, inverse queries apply `U†`. -/
def uPort {q : ℕ} (U : QOp q) : Bool → Superop (Bits q) (Bits q) :=
  fun b => conjBy (if b then Uᴴ else U)

/-- The **quantum query oracle of a classical function** `f : {0,1}^a → {0,1}^b`:
`|x, y⟩ ↦ |x, y ⊕ f(x)⟩` (p. 26: "makes quantum queries to a classical oracle `F`"). -/
def xorOracle {a b : ℕ} (f : Bits a → Bits b) : QOp (a + b) :=
  fun z z' =>
    if (splitBits a b z).1 = (splitBits a b z').1 ∧
        (splitBits a b z).2 = fun j => xor ((splitBits a b z').2 j) (f (splitBits a b z').1 j)
    then 1 else 0

/-- The port of a classical function oracle (it is its own inverse). -/
def fPort {a b : ℕ} (f : Bits a → Bits b) : Bool → Superop (Bits (a + b)) (Bits (a + b)) :=
  fun _ => conjBy (xorOracle f)

/-! ## Efficiency -/

/-- **Uniform QPT** (p. 11: "QPT stands for quantum polynomial time"): a polynomial-time classical
machine maps the classical input `inp a` to the code of the program `P a`. -/
def UniformQPT {α : Type*} {k : ℕ} {ar : α → Fin k → ℕ} {i o : α → ℕ} (inp : α → Str)
    (P : (a : α) → Prog k (ar a) (i a) (o a)) : Prop :=
  ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ a, g (inp a) = (P a).enc

/-- A non-uniform family of programs of **polynomial size**: the adversaries ("every QPT
adversary"). -/
def PolySize {k : ℕ} {ar : ℕ → Fin k → ℕ} {i o : ℕ → ℕ}
    (A : (n : ℕ) → Prog k (ar n) (i n) (o n)) : Prop :=
  ∃ q : Polynomial ℕ, ∀ n, (A n).size ≤ q.eval n

/-- A polynomially bounded function. -/
def PolyBounded (f : ℕ → ℕ) : Prop := ∃ q : Polynomial ℕ, ∀ n, f n ≤ q.eval n

/-- **Negligible** (p. 11), the published notion: nonnegative and eventually below `n^{-c}` for
every `c > 0`. -/
abbrev Negligible := QAdvFew.PoQOracle.Negligible

/-! ## Strings -/

/-- A bit string as a string. -/
def toStr {a : ℕ} (x : Bits a) : Str := List.ofFn x

/-- The first `b` bits of a string (missing bits read `0`). -/
def ofStr (b : ℕ) (s : Str) : Bits b := fun j => s.getD j false

/-- An injective pairing of strings. -/
def pairS (s t : Str) : Str := encNat s.length ++ s ++ t

/-- A natural number in binary, length-prefixed. -/
def encBin (v : ℕ) : Str := encNat (Nat.bits v).length ++ Nat.bits v

/-- The uniform average of a real function over a finite type. -/
def avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ a, f a

/-! ## Classical primitives with post-quantum security -/

/-- The inverting probability of an inverter `A` (for each input length `L`, a program reading the
`L`-bit image and writing a `λ`-bit preimage candidate):
`Pr_{x ← {0,1}^λ}[f(A(f(x))) = f(x)]`. -/
def owfSuccess (f : Str → Str) (lam : ℕ) (A : (L : ℕ) → Prog 0 noPorts L lam) : ℝ :=
  avg fun x : Bits lam =>
    let y := f (toStr x)
    ∑ x' : Bits lam, if f (toStr x') = y then
      ((A y.length).chan (noOracle 0) (ketbra (toBits y) (toBits y)) x' x').re else 0

/-- **Post-quantum one-way function**: polynomial-time computable, and every polynomial-size
quantum inverter succeeds with negligible probability. -/
def IsPQOWF (f : Str → Str) : Prop :=
  PolyTimeComputable f ∧
    ∀ A : (lam : ℕ) → (L : ℕ) → Prog 0 noPorts L lam,
      (∃ q : Polynomial ℕ, ∀ lam L, (A lam L).size ≤ q.eval (lam + L)) →
      ∃ ν, Negligible ν ∧ ∀ lam, owfSuccess f lam (A lam) ≤ ν lam

/-- **Post-quantum one-way functions exist.** -/
def PQOWFExist : Prop := ∃ f, IsPQOWF f

/-- The keyed function `PRF(k, ·) : {0,1}^{ℓi} → {0,1}^{ℓo}` computed by the algorithm `g`. -/
def prfFn (g : Str → Str) (li lo lam : ℕ) (key : Bits lam) (x : Bits li) : Bits lo :=
  ofStr lo (g (pairS (toStr key) (toStr x)))

/-- **Post-quantum pseudorandom function** with input length `ℓi(λ)` and output length `ℓo(λ)`:
polynomial-time computable, and no polynomial-size adversary with quantum queries distinguishes
`PRF(k, ·)` for a uniform key `k ∈ {0,1}^λ` from a uniformly random function with more than
negligible advantage. -/
def IsPQPRF (li lo : ℕ → ℕ) (g : Str → Str) : Prop :=
  PolyTimeComputable g ∧
    ∀ A : (lam : ℕ) → Prog 1 (fun _ => li lam + lo lam) 0 1, PolySize A →
      ∃ ν, Negligible ν ∧ ∀ lam,
        |avg (fun key : Bits lam =>
            probOne ((A lam).chan (fun _ => fPort (prfFn g (li lam) (lo lam) lam key)) 1)) -
          avg (fun f : Bits (li lam) → Bits (lo lam) =>
            probOne ((A lam).chan (fun _ => fPort f) 1))| ≤ ν lam

/-- **Post-quantum PRFs exist**: for all polynomially bounded input and output lengths. -/
def PQPRFExist : Prop :=
  ∀ li lo : ℕ → ℕ, PolyBounded li → PolyBounded lo → ∃ g, IsPQPRF li lo g

/-- The bit length used for elements of `[d]`: the least `ℓ` with `d ≤ 2^ℓ`. -/
def domLen (d : ℕ) : ℕ := Nat.clog 2 d

/-- The keyed map `PRP(k, ·)` on `domLen d`-bit strings computed by the algorithm `g`, which also
receives the domain size `d` (in binary). -/
def prpFn (g : Str → Str) (d lam : ℕ) (key : Bits lam) (x : Bits (domLen d)) : Bits (domLen d) :=
  ofStr (domLen d) (g (pairS (encBin d) (pairS (toStr key) (toStr x))))

/-- The oracle function of a map on `[d]`: `x ↦ π(x)` for `x ∈ [d]`, `x ↦ x` outside `[d]`. -/
def domExt (d : ℕ) {ℓ : ℕ} (π : Bits ℓ → Bits ℓ) (x : Bits ℓ) : Bits ℓ :=
  if bval x < d then π x else x

/-- A permutation of `[d]` as a map on `domLen d`-bit strings (identity outside `[d]`). -/
def permFn {d : ℕ} (π : Equiv.Perm (Fin d)) (x : Bits (domLen d)) : Bits (domLen d) :=
  if h : bval x < d then bitsOfNat (domLen d) (π ⟨bval x, h⟩) else x

/-- **Definition 3.9** (p. 18): a **post-quantum pseudorandom permutation over `[d]`**,
`d = d(λ)`: efficient deterministic algorithms `PRP, PRP⁻¹`, such that for every key `PRP(k, ·)` and
`PRP⁻¹(k, ·)` are permutations of `[d]` inverse to each other, and every polynomial-size adversary
making quantum queries to both has negligible advantage in distinguishing them from a uniformly
random permutation `P` of `[d]` and `P⁻¹`. -/
def IsPQPRP (d : ℕ → ℕ) (P Pinv : Str → Str) : Prop :=
  PolyTimeComputable P ∧ PolyTimeComputable Pinv ∧
    (∀ lam (key : Bits lam), ∃ π : Equiv.Perm (Fin (d lam)), ∀ i : Fin (d lam),
      prpFn P (d lam) lam key (bitsOfNat _ i) = bitsOfNat _ (π i) ∧
      prpFn Pinv (d lam) lam key (bitsOfNat _ i) = bitsOfNat _ (π.symm i)) ∧
    ∀ A : (lam : ℕ) → Prog 2 (fun _ => domLen (d lam) + domLen (d lam)) 0 1, PolySize A →
      ∃ ν, Negligible ν ∧ ∀ lam,
        |avg (fun key : Bits lam =>
            probOne ((A lam).chan (fun p => if (p : ℕ) = 0
              then fPort (domExt (d lam) (prpFn P (d lam) lam key))
              else fPort (domExt (d lam) (prpFn Pinv (d lam) lam key))) 1)) -
          avg (fun π : Equiv.Perm (Fin (d lam)) =>
            probOne ((A lam).chan (fun p => if (p : ℕ) = 0
              then fPort (permFn π) else fPort (permFn π.symm)) 1))| ≤ ν lam

/-- **A post-quantum PRP over `[d]` exists.** -/
def PQPRPExists (d : ℕ → ℕ) : Prop := ∃ P Pinv, IsPQPRP d P Pinv

end ObfArbQC


