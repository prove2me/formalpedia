-- Prove2me | Definitions.hex_78.hex_91.Def_UniformFourier
-- name    : UniformFourier
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T16:32:59.715077+00:00
-- url     : https://prove2.me/theorems/78913d6b-f86f-5168-8e01-a9d4ab83ff69
-- title:
--   The exact complex-arithmetic RAM of OpenAI's uniform Fourier transform challenge, with the DFT and convolution goals
-- statement:
--   For OpenAI, *An explicit power saving for the exact discrete Fourier transform*, OpenAI Math Release preprint, September 25, 2026: the definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/UniformFourier.lean` (openai/math, result family 130), copied unchanged except that `import Mathlib` is narrowed to the two Mathlib modules they use (every declaration of the file elaborates to the same term).
--
--   The paper, p. 1: “For $d \ge 1$, put $\zeta_d = \exp(2\pi i/d)$ and let $F_d = (\zeta_d^{jk})_{0 \le j,k < d}$ be the unnormalized discrete Fourier matrix.”
--
--   Its model, p. 2: “Our model has complex registers and integer address registers. A complex field operation has unit cost. In the computation on the input vector, only addition, subtraction, and multiplication by prepared, input-independent scalars are used. Every such operation is charged. Division is used in scalar preparation only, with a proof that its denominator is nonzero. Integer operations and random access on $O(\log(n+2))$-bit words also have unit cost; a fixed number of such words may represent an address or integer. All constants implicit in these conventions are independent of $n$.” And: “We supply an explicitly specified Fourier root depending on $n$. Equivalently, a root-of-unity operation returns the specified $\zeta_d$, at unit cost, for a stated order $d$. The theorem below needs only one such root, of polynomial order. Preparing other scalars from it, constructing the schedule, and organizing the arrays are included in the running time. We do not assume that field operations on rational constants can generate roots of arbitrarily large order. There is no bound on complex coefficients or intermediate magnitudes, and no finite-precision or numerical-stability assertion.”
--
--   Its constants, p. 2: “Define the absolute constants $m = 10^6$, $W_* = 2^{71}$, $\Delta = 6871402692000000$, $\lambda = m - \dfrac{\Delta}{W_*}$, $\theta = \log_m \lambda$. (1.1)”
--
--   The results the DFT goal states, p. 2: “There is a single deterministic algorithm which, for every positive integer $n$ and every $x \in \mathbb{C}^n$, computes $F_n x$ exactly. In the model above, including scalar preparation, schedule construction, and index work, its running time is $O\big(n(\log n)^{\theta}(\log\log n)^{4-\theta}\big)$ (1.2) as $n \to \infty$. It suffices to supply the specified root $\zeta_{D_*}$ for an explicitly computable integer $D_* < 1024n^3$.” (Theorem 1.1) and “In the same model, the transform is computable at every length in $O\big(n(\log n)^{1-10^{-13}}\big) = o(n \log n)$ time.” (Corollary 1.2).
--
--   The convolution, p. 3 (Corollary 1.3): “There is a single deterministic algorithm which, for every positive integer $n$ and every $a, b \in \mathbb{C}^n$, computes the linear convolution $c_k = \sum_{0 \le r,s < n,\ r+s=k} a_r b_s$, $0 \le k \le 2n-2$.” and “In the exact complex field-operation, specified-root, and address cost model above, with general field multiplication permitted for the pointwise products, the total running time, including scalar preparation, schedule construction, padding, and index work, is $O\big(n(\log n)^{\theta}(\log\log n)^{4-\theta}\big)$ $(n \to \infty)$, and hence is eventually $O(n(\log n)^{1-10^{-13}})$. This is a bilinear arithmetic algorithm, not an input-linear circuit: its pointwise products multiply a value linear in $a$ by a value linear in $b$.” In Section 5.5, p. 24: “The single specified root supplied for that length can be reused in all three calls. Its explicitly computable order satisfies $D_* < 1024M^3 < 8192n^3$”, where $M = 2n-1$.
--
--   **Root and vectors.** `ExactFourier.zeta n` is $\exp(2\pi i/n)$ (equal to $1$ at $n = 0$); `PowerSaving.root` is the same function. `Vec n` is a function $\{0,\dots,n-1\} \to \mathbb{C}$. `dft n x` has entries $\sum_{k<n} \zeta_n^{jk} x_k$. `conv n x y` has the $2n-1$ entries (truncated subtraction) $\sum_{r,s<n,\ r+s=k} x_r y_s$.
--
--   **Arrays.** `Tape α` is a length together with a function on $\{0, \dots, \text{len}-1\}$. `look` reads an entry, returning a default out of range; `set` writes one entry (ignored out of range); `tab`, `sow` and `map` build arrays; the two lemmas evaluate `look`. These definitions are the memory of the machine.
--
--   **Types.** `RAM.Ty` consists of words (`w`, natural numbers), complex numbers (`c τ`) with a tag `τ` among scalar, left, right and both (`Paint`), pairs (`p`) and arrays (`a`). `Ty.T` is the set of values of a type and `Ty.blank` its default.
--
--   **Costs.** A `Bill` is a value with a work count, a peak and a validity proposition. Sequencing (`pass`) adds work, takes the larger peak and requires both validities; `pay` adds work and raises the peak; `steps` iterates a billed step; `Bill.sow` and `Bill.tab` build an array of length $\ell$, charging for each write and an additional $1 + \ell$.
--
--   **Instructions.** `NOp` lists the word operations: sum, truncated difference, product, quotient and remainder (quotient by $0$ is $0$, remainder by $0$ is the first argument), and less-than. `Atom` lists the atomic instructions, each of one unit of work: a natural literal; a word operation; the complex constants $0$ (any tag) and $1$ (scalar); addition and subtraction within a tag; multiplication of any tagged value by a scalar (`scale`); inversion of a scalar, valid only if it is nonzero; the product of a left and a right value (`cross`), available only when the program's Boolean flag allows it; identity, projections, array length and array lookup. No instruction turns a complex number into a word. The peak records the results of literals and word operations, array lengths, loop counts, the sizes of array constructions and recursion depths.
--
--   **Programs.** `Code allow r s t` is a syntax of programs from type `s` to type `t`: atoms, composition, pairing, a zero test on a word, counted loops, array construction (`tab`, `sow`), inclusion of closed programs, and recursion of bounded depth (`call`, `descend`). `Code.run` gives its bill; `depthRun` is the bounded recursion. `Prog` is a program with no open recursive call, and `run` runs it.
--
--   **Constants and time bounds.** `paperM`, `paperW`, `paperDelta`, `paperMultiplier` and `theta` are $m$, $W_*$, $\Delta$, $\lambda$ and $\theta = \ln\lambda / \ln m$; `decimalExponent` is $1 - 10^{-13}$. `paperTime`, `decimalTime` and `nlogn` are $n(\ln n)^{\theta}(\ln\ln n)^{4-\theta}$, $n(\ln n)^{1-10^{-13}}$ and $n\ln n$. `TimeBounds W` states $W = O(\texttt{paperTime})$, $W = O(\texttt{decimalTime})$ and $W = o(\texttt{nlogn})$ as $n \to \infty$.
--
--   **The two goals.** `DFTProgram order solve W` says there is one $c$ such that for every $n > 0$, with $C = (n+2)^c$: $W(n) + 10(n+2) \le C$; the run of `order` on $n$ is valid with peak at most $C$ and returns $D$ with $0 < D < 1024n^3$ and $D \le C$; and for every $x \in \mathbb{C}^n$ the run of `solve` on $(n, \zeta_D, x)$ is valid with peak at most $C$, the work of the two runs plus $1$ is at most $W(n)$, and the value is the array $\mathrm{DFT}_n x$. `order` and `solve` allow no cross products. `ConvProgram` is the same for two inputs $x, y$ and the output $x * y$, with $D < 1024(2n-1)^3$ and a `solve` that may use cross products. The kinds `dftInKind`, `dftOutKind`, `convInKind`, `convOutKind` are the input and output types. `DFTGoal` and `ConvGoal` assert that such programs and a $W$ satisfying `TimeBounds` exist.
--
--   *Formalization note.* The machine is narrower than the paper's description in two ways. There is no instruction writing a single cell of an existing array at unit cost: reading is unit cost, but arrays are made only by the two constructions `tab` and `sow`, which charge at least the length of the array. The word operations are the six of `NOp`; there are no signed integers and no bitwise operations. The two goals ask for programs of this machine.
--
--   *Formalization note.* `ConvProgram` supplies one root and requires its order to be below $1024(2n-1)^3$. Corollary 1.3 itself prints no bound on the order; the bound is the one its proof states in Section 5.5.
--
--   *Formalization note.* This bundle declares `OAI.ExactFourier.zeta` itself. The published definition `ExactFourier` declares the same function under the same name, so the two bundles cannot be imported into one file.
-- source:
--   OpenAI, An explicit power saving for the exact discrete Fourier transform, OpenAI Math Release preprint, September 25, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-explicit-power-saving-for-the-exact-discrete-Fourier-transform-September-25-2026/main.pdf, pp. 1–3, §1.1 (arithmetic model) with Theorem 1.1, Corollaries 1.2 and 1.3; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniformFourier.lean (result family 130), Apache License 2.0

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OAI

namespace ExactFourier
noncomputable def zeta (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
end ExactFourier

/-!
# Exact scalar and index RAM used for the algorithm

Finite, first-order, expression/program syntax. Arrays below are random-access arrays of
registers (an array-valued register holds its address). An expression building an array uses
a fresh array; `sow` builds by a loop of writes instead of a loop supplying consecutive
entries. Programs have their usual sequential stack evaluation. Evaluation here records work
(including stack, index and array work), the high water mark on produced/logically looped-over
integer values (addresses *within* arrays are integers too), the value, and the side condition
required along the executed path (in particular no division by zero). The charged units of
work are constant time; as usual constant rescalings between ways to charge a fixed number
of scalar or address operations are immaterial.

Enough address bits must be provided BOTH for the integer high water mark (and inputs), AND
for the work bound together with input size, as will be required in the theorem. Indeed we
use the particularly simple RAM convention where temporaries aren't reused: one work unit can
leave at most a constant number of cells (stack, pairs or array cells); whenever many array
entries are made their number is charged. So a constant number of words of those sizes also
suffices for arena addresses. Nothing charges constant work for changing an already published
array to a different array as a whole. Register and stack layouts, and the convention whether
registers hold pairs or addresses of pairs, only have constant factors (the program is fixed).

Scalar and data field registers are separated. Tests and loop/request sizes are on nonnegative
integer registers. There is no instruction for an arbitrary complex constant. A supplied
specified root will be an input. Divisions are on prepared scalars; valid runs require every
such denominator nonzero; the side condition is *not* a test performed by the algorithm.
The Bool mode on the syntax allows or prohibits general products (two-input convolution
versus the transform); even when allowed we use separate register kinds before and after
the bilinear products.

Definitions are mathematical operation-count semantics, not a model of running Lean code.
E.g. a function on Fin n represents the n cells of a random-access array, not a function
closure at runtime.
-/

namespace PowerSaving

universe u v

variable {α : Type u} {β : Type v}

/-- Register arrays. -/
structure Tape (α : Type u) where
  len : ℕ
  pos : Fin len → α

namespace Tape

def empty (α : Type u) : Tape α := ⟨0, Fin.elim0⟩

/-- Materialized array. -/
def tab (n : ℕ) (f : ℕ → α) : Tape α := ⟨n, fun i => f i.val⟩

/-- Read with fixed out of bounds default. -/
def look (v : Tape α) (i : ℕ) (z : α) : α :=
  if h : i < v.len then v.pos ⟨i,h⟩ else z

@[simp] theorem look_of_lt (v : Tape α) (z : α) {i} (h : i < v.len) :
    v.look i z = v.pos ⟨i,h⟩ := by simp [look, h]

@[simp] theorem look_of_le (v : Tape α) (z : α) {i} (h : v.len ≤ i) :
    v.look i z = z := by simp [look, Nat.not_lt.mpr h]

/-- Semantics of a write into fresh storage; out-of-range writes are ignored. Only used
  during construction, never a whole-tape functional update instruction. -/
def set (v : Tape α) (i : ℕ) (x : α) : Tape α :=
  ⟨v.len, fun j => if j.val = i then x else v.pos j⟩

def sow (len count : ℕ) (z : α) (f : ℕ → ℕ × α) : Tape α :=
  iter count
where
  iter : ℕ → Tape α
  | 0 => tab len (fun _ => z)
  | i+1 => (iter i).set (f i).1 (f i).2

def map (f : α → β) (v : Tape α) : Tape β := ⟨v.len, fun i => f (v.pos i)⟩

end Tape

namespace RAM

inductive Paint
  | scalar
  | left
  | right
  | both

inductive Ty
  | w
  | c : Paint → Ty
  | p : Ty → Ty → Ty
  | a : Ty → Ty

open Ty

abbrev sc := c .scalar

@[reducible] def Ty.T : Ty → Type
  | w => ℕ
  | c _ => ℂ
  | p s b => s.T × b.T
  | a b => Tape b.T

noncomputable def Ty.blank : (t : Ty) → t.T
  | w => 0
  | c _ => 0
  | p s t => (s.blank, t.blank)
  | a b => Tape.empty b.T

/-- One basic work unit below pays for O(1) primitive RAM operations; includes loop and
  stack overhead. `peak` tracks produced/needed integer quantities beyond inputs
  (total allocation for stack and array bases is covered separately by work). -/
structure Bill (α : Type u) where
  val : α
  work : ℕ
  peak : ℕ
  valid : Prop

namespace Bill

/-- Charge some work and optionally a new word bound. -/
def pay (b : Bill α) (n : ℕ) (m : ℕ) : Bill α :=
  ⟨b.val, b.work+n, max b.peak m, b.valid⟩

/-- Both computations are evaluated. -/
def pass (b : Bill α) (f : α → Bill β) : Bill β :=
  let d := f b.val
  ⟨d.val, b.work+d.work, max b.peak d.peak, b.valid ∧ d.valid⟩

def one (x : α) : Bill α := ⟨x,1,0,True⟩
def word (x : ℕ) : Bill ℕ := ⟨x,1,x,True⟩

/-- Execute f 0 through f (n-1), iterating an accumulator. -/
def steps (init : α) (f : ℕ → α → Bill α) : ℕ → Bill α
  | 0 => Bill.one init
  | i+1 => ((steps init f i).pass (f i)).pay 1 (i+1)

/-- Build Tape len by count writes (initialized with a blank z). -/
def sow (len count : ℕ) (z : α) (f : ℕ → Bill (ℕ × α)) : Bill (Tape α) :=
  (steps (Tape.tab len (fun _ => z))
    (fun i v => (f i).pass (fun s => one (v.set s.1 s.2))) count).pay (1+len) len

/-- Build Tape len. As for sow we can first allocate then perform writes. -/
def tab (len : ℕ) (z : α) (f : ℕ → Bill α) : Bill (Tape α) :=
  sow len len z (fun i => (f i).pass (fun y => one (i,y)))

end Bill

inductive NOp
  | add | sub | mul | div | mod | lt  -- truncated subtraction; compare returns 1 or 0

inductive Atom (allow : Bool) : Ty → Ty → Type
  | lit {a} (n : ℕ) : Atom allow a w
  | int (f : NOp) : Atom allow (p w w) w
  | cz (t) {a} : Atom allow a (c t)
  | cone {a} : Atom allow a sc
  | add (t) : Atom allow (p (c t) (c t)) (c t)
  | sub (t) : Atom allow (p (c t) (c t)) (c t)
  | scale (t) : Atom allow (p sc (c t)) (c t)
  | inv : Atom allow sc sc
  | cross (h : allow = true) :
      Atom allow (p (c .left) (c .right)) (c .both)
  | id {a} : Atom allow a a
  | fst {a b} : Atom allow (p a b) a
  | snd {a b} : Atom allow (p a b) b
  | len {s} : Atom allow (a s) w
  | look {s} : Atom allow (p (a s) w) s

noncomputable def NOp.run : NOp → (ℕ × ℕ) → Bill ℕ
  | .add, (i,j) => Bill.word (i+j)
  | .sub, (i,j) => Bill.word (i-j)
  | .mul, (i,j) => Bill.word (i*j)
  | .div, (i,j) => Bill.word (i/j) -- includes usual guard (returns zero)
  | .mod, (i,j) => Bill.word (i%j) -- like Lean: returns i if j=0
  | .lt, (i,j) => Bill.word (if i<j then 1 else 0)

noncomputable def Atom.run {allow a b} : Atom allow a b → a.T → Bill b.T
  | .lit n, _ => Bill.word n
  | .int f, x => f.run x
  | .cz _, _ => Bill.one 0
  | .cone, _ => Bill.one 1
  | .add _, (x,y) => Bill.one (x+y)
  | .sub _, (x,y) => Bill.one (x-y)
  | .scale _, (x,y) => Bill.one (x*y)
  | .inv, x => ⟨x⁻¹,1,0,x ≠ 0⟩
  | .cross _, (x,y) => Bill.one (x*y)
  | .id, x => Bill.one x
  | .fst, x => Bill.one x.1
  | .snd, x => Bill.one x.2
  | .len, x => Bill.word x.len
  | @Atom.look _ s, (x,i) => Bill.one (x.look i s.blank)

abbrev Port := Option (Ty × Ty)

/-- `call` is internal for bounded recursion; a program has Port = none. `loop`, `tab`
  and `sow` retain the input to access parameters in the body. `descend` sets up bounded
  recursion, reading fuel and initial argument. -/
inductive Code (allow : Bool) : Port → Ty → Ty → Type
  | atom {r s t} (op : Atom allow s t) : Code allow r s t
  | comp {r s t u} (f : Code allow r s t) (g : Code allow r t u) : Code allow r s u
  | fork {r s t u} (f : Code allow r s t) (g : Code allow r s u) : Code allow r s (p t u)
  | ifz {r s t} (q : Code allow r s w) (f g : Code allow r s t) : Code allow r s t
  | loop {r s t} (n : Code allow r s w) (init : Code allow r s t)
      (body : Code allow r (p s (p w t)) t) : Code allow r s t
  | tab {r s t} (n : Code allow r s w)
      (body : Code allow r (p s w) t) : Code allow r s (a t)
  | sow {r s t} (n count : Code allow r s w)
      (body : Code allow r (p s w) (p w t)) : Code allow r s (a t)
  | importClosed {r s t} (f : Code allow none s t) : Code allow r s t
  | call {s t} : Code allow (some (s,t)) s t
  | descend {r s t} (base : Code allow none s t)
      (body : Code allow (some (s,t)) s t) : Code allow r (p w s) t

@[reducible] def Handler : Port → Type
  | none => Unit
  | some (s,t) => s.T → Bill t.T

def depthRun (base : α → Bill β)
    (step : (α → Bill β) → (α → Bill β)) : ℕ → α → Bill β
  | 0, x => (base x).pay 1 0
  | n+1, x => (step (depthRun base step n) x).pay 1 (n+1)

noncomputable def Code.run {allow r s t} : Code allow r s t → Handler r → s.T → Bill t.T
  | .atom op, _, x => op.run x
  | .comp f g, h, x => ((f.run h x).pass (g.run h)).pay 1 0
  | .fork f g, h, x => (f.run h x).pass (fun y => (g.run h x).pass (fun z => Bill.one (y,z)))
  | .ifz q f g, h, x => ((q.run h x).pass (fun y =>
      if (y : ℕ) = 0 then f.run h x else g.run h x)).pay 1 0
  | .loop n init body, h, x =>
      ((n.run h x).pass (fun l => (init.run h x).pass (fun y =>
        Bill.steps y (fun i z => body.run h (x,(i,z))) l))).pay 1 0
  | @Code.tab _ _ _ t n body, h, x =>
      ((n.run h x).pass (fun l =>
        Bill.tab l t.blank (fun i => body.run h (x,i)))).pay 1 0
  | @Code.sow _ _ _ t n count body, h, x =>
      ((n.run h x).pass (fun l => (count.run h x).pass (fun k =>
        Bill.sow l k t.blank (fun i => body.run h (x,i))))).pay 1 0
  | .importClosed f, _, x => (f.run () x).pay 1 0
  | .call, h, x => (h x).pay 1 0
  | .descend base step, _, (k,x) =>
      (depthRun (base.run ()) (step.run) k x).pay 1 k

abbrev Prog (allow : Bool) (s t : Ty) := Code allow none s t

noncomputable abbrev run {allow s t} (f : Prog allow s t) (x : s.T) : Bill t.T :=
  f.run () x

end RAM
end PowerSaving


namespace PowerSaving
noncomputable section
open RAM RAM.Ty Filter Asymptotics

def paperM : ℝ := 1000000
def paperW : ℝ := ((2 : ℕ) : ℝ) ^ (71:ℕ)
def paperDelta : ℝ := 6871402692000000
def paperMultiplier := paperM - paperDelta / paperW
def theta : ℝ := Real.log paperMultiplier / Real.log paperM
def decimalExponent : ℝ := 1 - 1/(10^(13:ℕ))

def paperTime (n : ℕ) : ℝ :=
  (n:ℝ) * (Real.log (n:ℝ)) ^ theta * (Real.log (Real.log (n:ℝ))) ^ (4-theta)

def decimalTime (n : ℕ) : ℝ := (n:ℝ) * (Real.log (n:ℝ)) ^ decimalExponent

def nlogn (n : ℕ) : ℝ := (n:ℝ) * Real.log (n:ℝ)

abbrev root := ExactFourier.zeta

abbrev Vec (n : ℕ) := Fin n → ℂ

def dft (n : ℕ) (x : Vec n) : Vec n :=
  fun j => ∑ k, (root n) ^ (j.val*k.val) * x k

def conv (n : ℕ) (x y : Vec n) : Vec (2*n-1) :=
  fun k => ∑ r : Fin n, ∑ s : Fin n, if r.val+s.val=k.val then x r*y s else 0

abbrev dftInKind := p w (p sc (a (c Paint.left)))
abbrev dftOutKind := a (c Paint.left)
abbrev convInKind := p w (p sc (p (a (c Paint.left)) (a (c Paint.right))))
abbrev convOutKind := a (c Paint.both)

def DFTProgram (order : Prog false w w) (solve : Prog false dftInKind dftOutKind)
    (W : ℕ → ℕ) : Prop :=
  ∃ cBound : ℕ, ∀ n : ℕ, 0<n →
    let cap := (n+2)^cBound
    let d := run order n
    W n + 10*(n+2) ≤ cap ∧ d.peak ≤ cap ∧ d.valid ∧
    0 < d.val ∧ d.val < 1024*n^3 ∧ d.val ≤ cap ∧
    ∀ x : Vec n,
      let result := run solve (n, root d.val, (⟨n,x⟩ : Tape ℂ))
      result.valid ∧ result.peak ≤ cap ∧ d.work+1+result.work ≤ W n ∧
      result.val = (⟨n, dft n x⟩ : Tape ℂ)

def ConvProgram (order : Prog false w w) (solve : Prog true convInKind convOutKind)
    (W : ℕ → ℕ) : Prop :=
  ∃ cBound : ℕ, ∀ n : ℕ, 0<n →
    let cap := (n+2)^cBound
    let d := run order n
    W n + 10*(n+2) ≤ cap ∧ d.peak ≤ cap ∧ d.valid ∧
    0 < d.val ∧ d.val < 1024*(2*n-1)^3 ∧ d.val ≤ cap ∧
    ∀ x y : Vec n,
      let result := run solve (n, root d.val, (⟨n,x⟩ : Tape ℂ),(⟨n,y⟩ : Tape ℂ))
      result.valid ∧ result.peak ≤ cap ∧ d.work+1+result.work ≤ W n ∧
      result.val = (⟨2*n-1, conv n x y⟩ : Tape ℂ)

def TimeBounds (W : ℕ → ℕ) : Prop :=
  let W' := fun n : ℕ => (W n : ℝ)
  W' =O[atTop] paperTime ∧ W' =O[atTop] decimalTime ∧ W' =o[atTop] nlogn

def DFTGoal : Prop := ∃ order solve W, DFTProgram order solve W ∧ TimeBounds W

def ConvGoal : Prop := ∃ order solve W, ConvProgram order solve W ∧ TimeBounds W

end
end PowerSaving

end OAI


