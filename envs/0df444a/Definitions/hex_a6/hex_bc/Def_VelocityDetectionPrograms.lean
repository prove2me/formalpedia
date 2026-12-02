-- Prove2me | Definitions.hex_a6.hex_bc.Def_VelocityDetectionPrograms
-- name    : VelocityDetectionPrograms
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T09:08:34.572154+00:00
-- url     : https://prove2.me/theorems/a6bc3392-a736-5858-b1dd-2119c5a0977a
-- title:
--   Machine encodings, effective force programs and the torus solution class (OpenAI's velocity-detection challenge)
-- statement:
--   The remaining definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/NavierStokesVelocity.lean` (openai/math, result family 376), after the part published as the bundle `Def_NavierStokesVelocity`. They are copied unchanged except for the imports and one proof: the challenge leaves the well-definedness of the half-tape value `TapeCodes.half` as `sorry`, and here it is the published theorem [`OAI.VelocityDetection.TapeCodes.half_wellDefined`](https://prove2.me/theorems/80ed4dcd-862a-4b78-93ad-82d13c0d91c4). The Navier–Stokes system, the two observations, the stack-machine update rules and the solution class on $\mathbb{R}^2 \times \mathbb{T}$ are in the imported bundle. Indices in Lean start at $0$, so the paper's $y$ and $u_3$ are `x 1` and `u t x 2`.
--
--   ## Encoding the machine
--
--   The paper (p. 10) says: “The only computational input is the injective local compiler of [12, Lemma 3.1]. Its output is a finite partial one-head table with states $i = 1, \ldots, N$, tape alphabet $\Sigma$, and an initial tape differing from the full blank symbol at finitely many cells. It has one terminal state, with no outgoing rule.” These definitions use a different encoding.
--
--   - A machine is Mathlib's Post–Turing machine `Turing.TM0.Machine` with symbols `Fin b` (blank $0$) and states `Fin N` (initial state $0$): each step either moves the head or writes a symbol. `TapeCodes.rule` and `TapeCodes.table` turn a step into a stack rule (write and stay, or rewrite the scanned symbol and move).
--   - Digits: the paper (p. 10) says “Let $b = |\Sigma| \ge 2$ and assign its symbols distinct digits $d_\alpha \in \{0, \ldots, b - 1\}$, with the full blank symbol assigned zero.” `TapeCodes.word` reads a word as base-$b$ digits, first letter least significant, and `TapeCodes.half` does so for a tape half up to trailing blanks; $b \ge 1$ is allowed. `TapeCodes.tape` gives the configuration $(q, x, y)$ of a tape. The paper: “The integer $\sum_{j \ge 0} d_{\alpha_j} b^j$ encodes an eventually blank stack whose top is $\alpha_0$.” “For a configuration, let $x$ encode the tape strictly left of the head, nearest cell first, and let $y$ encode the head cell and the tape to its right.” The paper then says: “If the rule reads $\alpha$, writes $\beta$ and enters state $i'$, then $d_\alpha = y \bmod b$, and the new stacks are” those of (22), which are `Stacks.update` of the imported bundle.
--   - `Prelude.table'` and `MachineHistory.table` add one start state, whose only move is to enter state $0$ without changing the tape; `MachineHistory.initial` is the configuration of the input word in that state. The paper: “The compiler first adds a nonterminal initial step, so these assertions include an input on which the original machine is already halted.”
--   - In place of a compiled table, each configuration carries a history number that records, step by step, the state and scanned symbol (`History.Configuration`, in the imported bundle). There is no designated terminal state: halting is the absence of a rule at the current state and scanned symbol.
--
--   ## Formal expressions and certified evaluation
--
--   The paper (p. 1): “An effective force prescription is a finite program evaluating $f$ and each requested mixed derivative, to any rational error, at computably supplied space-time arguments. It also gives the finite derivative bounds used in the construction. There is no computational complexity requirement.”
--
--   - `Effective.Expr` is the syntax of formulas built from rational constants, variables, sum, negation, product, reciprocal and a "flat" node $P(1/x)\,g(x)$, where $g(x) = e^{-1/x}$ for $x > 0$ and $0$ otherwise; `Effective.Expr.eval` gives the real value (a reciprocal of $0$ is $0$) and `Effective.Expr.diff` the formal derivative.
--   - `Effective.Ball` is rational interval arithmetic (centre and radius), with `Effective.flatRound` enclosing the flat node and `Effective.Expr.safe` requiring every reciprocal to be taken of a ball that excludes $0$.
--   - `Effective.trial` evaluates a derivative of a formula at precision $k$ from rational approximations within $2^{-k}$ (`Effective.Names`) and returns the centre if the enclosure is safe and narrow enough.
--   - `Effective.RationalBox.boundTrial` bounds a derivative on a rational box by summing enclosures over a grid of cells.
--   - A program (`Effective.MachineRecipe.Program`) is the triple of a number $B$, a machine and a word; `Effective.MachineRecipe.Program.evaluate` and `Effective.MachineRecipe.Program.derivativeBounds` search for the first successful precision. `Effective.MachineRecipe.Program.Represents` says that for a family $F(\nu, t, x)$, every mixed derivative in $(\nu, t, x)$ is returned to within any rational $\varepsilon > 0$ at every point with $\nu > 0$ given by such approximations, and that on every rational box with $\nu$ bounded below by a positive rational the search returns a bound. Times are arbitrary reals, negative ones included. The definition does not assert that these functions are computable in the sense of Mathlib's `Computable`.
--   - `Effective.ComputableReal` says that a real has a computable sequence of rationals within $2^{-k}$ of it; the paper (p. 1): “The viscosity $\nu > 0$ is fixed and computable.”
--
--   ## The forces
--
--   The smooth step. The paper (p. 5): “Use the effective nondecreasing smooth step” $b(r) = e^{-1/r}$ for $r > 0$, $b(r) = 0$ for $r \le 0$, and $\theta(r) = b(r)/(b(r) + b(1 - r))$. `Effective.Recipe.step` is this $\theta$. On p. 11: “Use the smooth step $\theta$ from Section 3.1, and put $\Theta(r) = \theta(2r - 1/2)$.”
--
--   **Plane construction** (`Effective.ArrayRecipe.field`), following §5 with different constants:
--   - The paper (p. 10): “Choose $m \ge 1$ effectively so that the two initial stacks are smaller than $b^m$, and define $B_n = b^{m+n}$, $K_n = NB_n^2 = K_0D^n$, $D = b^2$.” And: “At level $n$, give the triple $(i, x, y)$ the address $k = 1 + x + B_ny + B_n^2(i - 1)$, $1 \le k \le K_n$.” Here the stack bound at level $n$ is $B_n = b^{|w|+1+n}$, the number of states $s = N + 1$ includes the start state, the history number $h$ is below $(sb)^n$, and the address in base $B$ of a configuration $(q, x, y, h)$ is $1 + x + By + B^2(sh + q)$, so that $D = s b^3$ and $K = s\,(b^{|w|+1})^2$. The initial address is $1 + B_0\,\langle w \rangle + B_0^2 N$, where $\langle w \rangle$ is the value of the input word. The paper (p. 10): “Thus every address with a defined instruction determines one target address $k'$ at level $n + 1$, and distinct defined addresses have distinct targets.”
--   - The paper (p. 11): “Introduce the scales $C_* = 3000$, $\Lambda = 4D$, $R_0 = 1024C_*(1 + \nu)\Lambda(K_0D + 2)$, $R_n = R_0\Lambda^n$, $S_n = 16R_n$, $T_n = S_{n+1}(K_{n+1} + 2)$, $t_0 = 1$, $t_{n+1} = t_n + T_n$.” The formulas here are the same with these $D$ and $K$.
--   - The paper (p. 11): “Let $s_i = 1$ for the terminal state and $s_i = -1$ for every other state. An address $k$ of state $i$ has center $p_{n,k} = (S_nk, s_iS_n)$.” Here the sign is $+1$ when the configuration has no rule and $-1$ otherwise. “The known initial configuration determines a center $p_*$ at level zero.”
--   - Centre paths: the paper (p. 11) says: “For a defined source address $k$ at level $n$, with target $k'$ in state $i'$, put” $Y_k = -(k + 2)S_n$ and $\theta_j(t) = \Theta(3(t - t_n)/T_n - (j - 1))$, $j = 1, 2, 3$. “Its center path on $[t_n, t_{n+1}]$ is” given by (26), which is `Effective.Recipe.center`. Gates: “To realize one center path, set $\chi(a) = \prod_{\ell=1}^{2} \theta(a_\ell + 3)\theta(3 - a_\ell)$, $\nabla^\perp = (\partial_{X_2}, -\partial_{X_1})$.” and “For $c = c_{n,k}$, $G = \dot c$ and $\xi = X - c(t)$, define $W_{n,k}(t, X) = \nabla^\perp [\chi(\xi/R_n)(G_1\xi_2 - G_2\xi_1)]$.” `Effective.Recipe.gate` is this curl written out.
--   - The paper (p. 12): “Let $W = 0$ on $[0, 1]$, and on $[t_n, t_{n+1}]$ sum (28) over every level-$n$ address with a defined rule.” `Effective.ArrayRecipe.field` sums the gates of all levels below a cutoff, over every configuration with a rule.
--   - The paper (p. 12): “The remaining force is a unit vertical impulse near $p_*$. Prescribe” (31): $f_h = \partial_tW + (W \cdot \nabla_X)W - \nu\Delta_XW$ and $g(t, X) = \theta'(t)\prod_{\ell=1}^{2} \theta'(X_\ell - (p_*)_\ell + 1/2)$, with $f(t, X, z) = (f_h(t, X), g(t, X))$. `Effective.residualCode` and `Effective.Recipe.impulse` are these.
--
--   **Torus construction** (`Effective.ChartRecipe.field`). The formulas differ from §3, which builds the torus force from a divergence-free field $V$ (taken in §4 to be the Hamiltonian field of [12]). The paper (p. 5) says: “Define a fixed bump on $\mathbb{R}^2$ by $g(Z) = \prod_{j=1}^{2} \theta(2(Z_j + 1))\theta(2(1 - Z_j))$.” And: “Let an effective integer $C \ge 1$ bound its first and second derivative norms.” It puts $b_n = 10^{-6}(2R)^{-n}$, $D_n = 2Cb_n^{-2}(1 + nL)R^{3n}$, $\delta_n = 1/(100(1 + D_n))$, $t_n = 2n$; “Block $n$ injects this bump over time $\delta_n$, runs $n$ complete periods of $V$ over another time $\delta_n$, and then waits for the next block.” It then says “Let $V_0$ be the single period of $V$ extended by zero outside $[0, 1]$.” and prescribes the force (12). Here instead:
--   - gates of the same shape act inside one chart, at scale $\lambda_P = (1024(KD^{P+1} + 4))^{-1}$, from the point $(1/4, 1/2)$, with terminal targets sent to height $-7/16$ relative to it;
--   - block $k \ge 0$ acts after time $k + 1$ for the duration $\delta_k = (2^{-k}/16) / (3(1 + 2B\nu/\rho_{k+1}^2))$, where $\rho_P = \lambda_P/16$ and $B$ is the program's number: a source weight injects a packet, supported within $\rho_{k+1}$ of the initial code in each coordinate, during the first eighth of the block and removes it again during the last eighth (the vertical source is the derivative of the weight);
--   - a clock runs forward through the first $k + 1$ stages of the gates during the second eighth of the block and back to zero during the sixth eighth;
--   - the packet is the product over the two coordinates of `SmoothBump.profile` of the offset from the initial code divided by $\rho_{k+1}$, in place of the paper's bump $g$, and $B$ takes the place of the paper's $C$ in the duration;
--   - the blocks are periodized over finitely many integer translates;
--   - `SmoothBump.profile`, whose second derivative the statement bounds by $B$, is $s \mapsto \theta(3s + 3)\,\theta(3 - 3s)$.
--
--   `Effective.MachineRecipe.force` assembles, for either domain, the horizontal residual $\partial_ta + (a \cdot \nabla)a - \nu\Delta a$ of the field $a$ and the vertical source. The paper writes its torus formulas (12) at viscosity one (“We first work at viscosity one.”, p. 4) and rescales them afterwards; here the viscosity $\nu$ enters the residual and the durations directly.
--
--   **Cutoffs.** The sums over blocks and levels are cut off at a number chosen from each query: from the first rational approximation of the time (or from the upper end of a box) a level cutoff, and, on the torus, from the approximations of the position (or the box) a range of integer translates. `Effective.MachineRecipe.timeCutoff`, `Effective.MachineRecipe.spaceCutoff`, `Effective.MachineRecipe.boxTimeCutoff` and `Effective.MachineRecipe.boxSpaceCutoff` compute these.
--
--   ## The torus solution class
--
--   The paper (pp. 1–2): “A classical competitor has continuous velocity, time derivative, spatial derivatives through order two, pressure and pressure gradient on every finite closed time cylinder, and satisfies the equations pointwise. On the torus its pressure is periodic and has mean zero.” “All integrals over a torus coordinate use one period and normalized Lebesgue measure.” The paper writes “$\mathbb{T} = \mathbb{R}/\mathbb{Z}$.” `TorusClass.ComparisonClass` states, for a velocity and pressure on $\mathbb{R}^3$: twice differentiable velocity and once differentiable pressure at each time $t \ge 0$, both periodic with integer periods (`PeriodicSpace.cover`), pressure of mean zero over $[0,1]^3$, a time derivative within $[0, \infty)$, and joint continuity of $u$, $\partial_tu$, the first two spatial derivatives, $p$ and $\nabla p$ on each $[0, T] \times \mathbb{R}^3$. The equations themselves are imposed separately, by `NavierStokes`.
-- source:
--   OpenAI, Velocity-Field Detection of Computation in Forced Navier-Stokes Flows, OpenAI Math Release preprint, September 27, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Velocity-Field-Detection-of-Computation-in-Forced-Navier-Stokes-Flows-September-27-2026/manuscript.pdf, p. 2, Theorem 1.1 and §§3, 5 (tape codes, effective force programs, solution classes); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/NavierStokesVelocity.lean (result family 376), Apache License 2.0

import Definitions.hex_94.hex_e7.Def_NavierStokesVelocity
import Theorems.hex_80.hex_ed.Thm_OAI_VelocityDetection_TapeCodes_half_wellDefined

namespace OAI

noncomputable section
namespace VelocityDetection.TapeCodes
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open Turing Stacks
variable {b N : ℕ} [NeZero b] [NeZero N]

def half (w : ListBlank (Fin b)) : ℕ :=
  w.liftOn word (by exact half_wellDefined)

def tape (q : Fin N) (T : Tape (Fin b)) : Stacks.Configuration (Fin N) :=
  ⟨q, half T.left, half T.right₀⟩

def rule (a : Fin b) (q : Fin N) : TM0.Stmt (Fin b) → Rule (Fin N) b
  | .move .left => ⟨q, a, .left⟩
  | .move .right => ⟨q, a, .right⟩
  | .write β => ⟨q, β, .stay⟩

def table (M : TM0.Machine (Fin b) (Fin N)) : Fin N → Fin b → Option (Rule (Fin N) b) :=
  fun q a => (M q a).map (fun p => rule a p.1 p.2)

end VelocityDetection.TapeCodes
end

noncomputable section
namespace VelocityDetection.Prelude
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open Stacks
variable {N b : ℕ} (hb : 0 < b)
  (table : Fin N → Fin b → Option (Rule (Fin N) b)) (q₀ : Fin N)

def rule (r : Rule (Fin N) b) : Rule (Fin (N + 1)) b :=
  ⟨r.target.castSucc, r.written, r.move⟩

def table' : Fin (N + 1) → Fin b → Option (Rule (Fin (N + 1)) b) :=
  Fin.lastCases (fun a => some ⟨q₀.castSucc, a, .stay⟩)
    (fun q a => (table q a).map rule)

def initial (x y : ℕ) : Configuration (Fin (N + 1)) := ⟨Fin.last N, x, y⟩

end VelocityDetection.Prelude
end

noncomputable section
namespace VelocityDetection.MachineHistory
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open Turing Stacks
variable {b N : ℕ} [NeZero b] [NeZero N]

def table (M : TM0.Machine (Fin b) (Fin N)) :
    Fin (N + 1) → Fin b → Option (Rule (Fin (N + 1)) b) :=
  Prelude.table' (TapeCodes.table M) 0

def initial (w : List (Fin b)) : Stacks.Configuration (Fin (N + 1)) :=
  Prelude.initial 0 (TapeCodes.word w)

end VelocityDetection.MachineHistory
end

noncomputable section
namespace VelocityDetection.Effective
open Polynomial Set Function Filter
open scoped BigOperators Topology ContDiff

abbrev Poly := List (ℕ × ℚ)

noncomputable def poly : Poly → Polynomial ℝ
  | [] => 0
  | (k,q)::ps => Polynomial.C (q:ℝ)*Polynomial.X^k + poly ps

def nextPoly : Poly → Poly
  | [] => []
  | (k,q)::ps => (k+2,q)::(k+1,-q*k)::nextPoly ps

noncomputable def flat (p : Poly) (x : ℝ) : ℝ :=
  (poly p).eval x⁻¹ * expNegInvGlue x

def polyBound : Poly → ℚ
  | [] => 0
  | (k,q)::ps => |q| *k.factorial + polyBound ps

inductive Expr (n : ℕ) where
  | rat : ℚ → Expr n
  | var : Fin n → Expr n
  | add : Expr n → Expr n → Expr n
  | neg : Expr n → Expr n
  | mul : Expr n → Expr n → Expr n
  | inv : Expr n → Expr n
  | flat : Poly → Expr n → Expr n
  deriving Inhabited

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.Expr
open Polynomial Set Function Filter
open scoped BigOperators Topology ContDiff
variable {n : ℕ}

noncomputable def eval (x : Fin n → ℝ) : Expr n → ℝ
  | .rat q => q
  | .var i => x i
  | .add a b => a.eval x + b.eval x
  | .neg a => -a.eval x
  | .mul a b => a.eval x * b.eval x
  | .inv a => (a.eval x)⁻¹
  | .flat p a => Effective.flat p (a.eval x)

def diff (i : Fin n) : Expr n → Expr n
  | .rat _ => .rat 0
  | .var j => .rat (if i=j then 1 else 0)
  | .add a b => .add (a.diff i) (b.diff i)
  | .neg a => .neg (a.diff i)
  | .mul a b => .add (.mul (a.diff i) b) (.mul a (b.diff i))
  | .inv a => .neg (.mul (a.diff i) (.mul (.inv a) (.inv a)))
  | .flat p a => .mul (.flat (nextPoly p) a) (a.diff i)

def jet : List (Fin n) → Expr n → Expr n
  | [], e => e
  | i::is, e => jet is (e.diff i)

end VelocityDetection.Effective.Expr
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped BigOperators Topology

structure Ball where
  center : ℚ
  radius : ℚ
  deriving Inhabited

def polyEval : Poly → ℚ → ℚ
  | [], _ => 0
  | (k,q)::ps, x => q*x^k+polyEval ps x

def expSum (q : ℚ) (n : ℕ) : ℚ := ∑ k ∈ Finset.range n, q^k / k.factorial

def expError (q : ℚ) (n : ℕ) : ℚ := |q|^n / n.factorial * 2

def flatRound (p : Poly) (q : ℚ) (n : ℕ) : Ball :=
  if q ≤ 0 then ⟨0,0⟩ else
  if |q⁻¹|/(n+1) ≤ (1/2:ℚ) ∧
      |polyEval p q⁻¹| *expError (-q⁻¹) n ≤ polyBound (nextPoly p)*|q| then
    ⟨polyEval p q⁻¹*expSum (-q⁻¹) n,|polyEval p q⁻¹| *expError (-q⁻¹) n⟩
  else ⟨0,polyBound (nextPoly p)*|q|⟩

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.Ball
open Set Filter Function
open scoped Topology

def atom (q : ℚ) : Ball := ⟨q,0⟩

def add (a b : Ball) : Ball := ⟨a.center+b.center,a.radius+b.radius⟩

def neg (a : Ball) : Ball := ⟨-a.center,a.radius⟩

def mul (a b : Ball) : Ball :=
  ⟨a.center*b.center,|a.center| *b.radius+|b.center| *a.radius+a.radius*b.radius⟩

def inv (a : Ball) : Ball :=
  ⟨a.center⁻¹,a.radius/(|a.center| *(|a.center|-a.radius))⟩

def invSafe (a : Ball) : Bool := decide (a.radius < |a.center|)

def flat (p : Poly) (a : Ball) (k : ℕ) : Ball :=
  let b := flatRound p a.center k
  ⟨b.center,b.radius+polyBound (nextPoly p)*a.radius⟩

end VelocityDetection.Effective.Ball
end

noncomputable section
namespace VelocityDetection.Effective.Expr
open Set Filter Function
open scoped Topology
variable {n : ℕ}

def round (a : Fin n → Ball) (k : ℕ) : Expr n → Ball :=
  Expr.rec (motive := fun _ => Ball)
    Ball.atom a
    (fun _ _ e f => e.add f)
    (fun _ e => e.neg)
    (fun _ _ e f => e.mul f)
    (fun _ e => e.inv)
    (fun p _ e => e.flat p k)

def safe (a : Fin n → Ball) (k : ℕ) : Expr n → Bool :=
  Expr.rec (motive := fun _ => Bool)
    (fun _ => true) (fun _ => true)
    (fun _ _ e f => e && f)
    (fun _ e => e)
    (fun _ _ e f => e && f)
    (fun e safe_e => safe_e && (e.round a k).invSafe)
    (fun _ _ e => e)

end VelocityDetection.Effective.Expr
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped Topology

noncomputable def coordinateD {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun s => f (update x i s)) (x i)

noncomputable def mixedD {n : ℕ} : List (Fin n) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | [], f => f
  | i::is, f => mixedD is (coordinateD i f)

def accuracy (k : ℕ) : ℚ := (1/2)^k

def Names {n : ℕ} (q : Fin n → ℕ → ℚ) (x : Fin n → ℝ) : Prop :=
  ∀ i k, |x i-(q i k:ℝ)| ≤ (accuracy k:ℝ)

def inputBall {n : ℕ} (q : Fin n → ℕ → ℚ) (k : ℕ) (i : Fin n) : Ball :=
  ⟨q i k,accuracy k⟩

def trial {n : ℕ} (e : Expr n) (is : List (Fin n)) (q : Fin n → ℕ → ℚ)
    (ε : ℚ) (k : ℕ) : Option ℚ :=
  let d := e.jet is
  let a := inputBall q k
  if d.safe a k && decide ((d.round a k).radius ≤ ε) then some (d.round a k).center else none

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.PeriodicSpace
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction

abbrev Torus (n : ℕ) := Fin n → AddCircle (1 : ℝ)

def cover {n : ℕ} (X : Coord n) : Torus n := fun i => (X i : AddCircle (1 : ℝ))

end VelocityDetection.PeriodicSpace
end

noncomputable section
namespace VelocityDetection.SmoothBump
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open TranslationGates

def profile (s : ℝ) : ℝ := window (((3 : ℕ) : ℝ)*s)

end VelocityDetection.SmoothBump
end

noncomputable section
namespace VelocityDetection.TorusClass
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators

abbrev Space := Coord 3

def measure : Measure Space := volume.restrict (Icc (0 : Space) 1)

def periodic (f : Space → ℝ) : Prop := FactorsThrough f PeriodicSpace.cover

def frame (i : Fin 3) : Space := Pi.single i 1

def D (i : Fin 3) (f : Space → ℝ) (x : Space) : ℝ := fderiv ℝ f x (frame i)

def dt (u : VectorField 3) (t : ℝ) (x : Space) (i : Fin 3) : ℝ :=
  derivWithin (fun s => u s x i) (Ici 0) t

structure ComparisonClass (u : VectorField 3) (p : ScalarField 3) : Prop where
  velocity_slices : ∀ t ≥ 0, ∀ i, ContDiff ℝ 2 (fun x => u t x i)
  pressure_slices : ∀ t ≥ 0, ContDiff ℝ 1 (p t)
  velocity_periodic : ∀ t ≥ 0, FactorsThrough (u t) PeriodicSpace.cover
  pressure_periodic : ∀ t ≥ 0, periodic (p t)
  pressure_mean : ∀ t ≥ 0, (∫ x, p t x ∂measure) = 0
  time_derivative : ∀ t ≥ 0, ∀ x i,
    HasDerivWithinAt (fun s => u s x i) (dt u t x i) (Ici 0) t
  velocity_continuous : ∀ T > 0, ∀ i,
    ContinuousOn (fun y : ℝ × Space => u y.1 y.2 i) (Icc 0 T ×ˢ univ)
  time_continuous : ∀ T > 0, ∀ i,
    ContinuousOn (fun y : ℝ × Space => dt u y.1 y.2 i) (Icc 0 T ×ˢ univ)
  gradient_continuous : ∀ T > 0, ∀ i k,
    ContinuousOn (fun y : ℝ × Space => D k (fun x => u y.1 x i) y.2) (Icc 0 T ×ˢ univ)
  second_continuous : ∀ T > 0, ∀ i k l,
    ContinuousOn (fun y : ℝ × Space => D l (D k (fun x => u y.1 x i)) y.2) (Icc 0 T ×ˢ univ)
  pressure_continuous : ∀ T > 0,
    ContinuousOn (fun y : ℝ × Space => p y.1 y.2) (Icc 0 T ×ˢ univ)
  pressure_gradient_continuous : ∀ T > 0, ∀ i,
    ContinuousOn (fun y : ℝ × Space => D i (p y.1) y.2) (Icc 0 T ×ˢ univ)

end VelocityDetection.TorusClass
end

noncomputable section
namespace VelocityDetection.MachineTorus
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators
open Turing Stacks
variable {b N : ℕ} [NeZero b] [NeZero N]

def initialAddress (w : List (Fin b)) : ℕ :=
  History.address (capacity b (w.length+1) 0) ⟨MachineHistory.initial (N := N) w,0⟩

end VelocityDetection.MachineTorus
end

noncomputable section
namespace VelocityDetection.Effective.Expr
open Set Function Filter
open scoped Topology BigOperators
variable {n m : ℕ}

instance : Add (Expr n) := ⟨Expr.add⟩

instance : Neg (Expr n) := ⟨Expr.neg⟩

instance : Sub (Expr n) := ⟨fun a b => .add a (.neg b)⟩

instance : Mul (Expr n) := ⟨Expr.mul⟩

instance : Inv (Expr n) := ⟨Expr.inv⟩

instance : Div (Expr n) := ⟨fun a b => .mul a (.inv b)⟩

instance (k : ℕ) : OfNat (Expr n) k := ⟨.rat k⟩

def subst (v : Fin m → Expr n) : Expr m → Expr n :=
  Expr.rec (motive := fun _ => Expr n)
    Expr.rat v
    (fun _ _ a b => .add a b)
    (fun _ a => .neg a)
    (fun _ _ a b => .mul a b)
    (fun _ a => .inv a)
    (fun p _ a => .flat p a)

def sumList : List (Expr n) → Expr n
  | [] => 0
  | e::es => e + sumList es

def sumFin (k : ℕ) (f : Fin k → Expr n) : Expr n := sumList (List.ofFn f)

def unaryD (e : Expr 1) (a : Expr n) : Expr n := (e.diff 0).subst (fun _ => a)

end VelocityDetection.Effective.Expr
end

noncomputable section
namespace VelocityDetection.Effective.Recipe
open Set Function Filter
open scoped Topology BigOperators
open _root_.OAI.VelocityDetection.Effective.Expr
variable {n : ℕ}

def glue (a : Expr n) : Expr n := .flat [(0,1)] a

def step (a : Expr n) : Expr n := glue a/(glue a+glue (1-a))

def pulse (a : Expr n) : Expr n := (step (.var 0 : Expr 1)).unaryD a

def window (a : Expr n) : Expr n := step (a+3)*step (3-a)

def windowD (a : Expr n) : Expr n := pulse (a+3)*step (3-a)-step (a+3)*pulse (3-a)

def theta (a T : Expr n) (j : ℕ) (t : Expr n) : Expr n :=
  step (2*(3*(t-a)/T-.rat j)-.rat (1/2))

def center (a T S S' σ : Expr n) (k l : ℕ) (t : Expr n) : Fin 2 → Expr n :=
  ![(1-theta a T 1 t)*S*.rat k+theta a T 1 t*S'*.rat l,
    -(1-theta a T 0 t)*S+(theta a T 0 t-theta a T 2 t)*(-(.rat k+2)*S)+
      theta a T 2 t*σ*S']

def gate (R : Expr n) (c G X : Fin 2 → Expr n) : Fin 2 → Expr n :=
  letI := neZeroTwo
  ![window ((X 0-c 0)/R)*(windowD ((X 1-c 1)/R)/R)*
      (G 0*(X 1-c 1)-G 1*(X 0-c 0))+
      window ((X 0-c 0)/R)*window ((X 1-c 1)/R)*G 0,
    window ((X 0-c 0)/R)*window ((X 1-c 1)/R)*G 1-
      (windowD ((X 0-c 0)/R)/R*window ((X 1-c 1)/R))*
        (G 0*(X 1-c 1)-G 1*(X 0-c 0))]

def impulse (t : Expr n) (p X : Fin 2 → Expr n) : Expr n :=
  letI := neZeroTwo
  pulse t*pulse (X 0-p 0+.rat (1/2))*pulse (X 1-p 1+.rat (1/2))

def packet (R : Expr n) (X : Fin 2 → Expr n) : Expr n :=
  letI := neZeroTwo
  window (3*(X 0/R))*window (3*(X 1/R))

end VelocityDetection.Effective.Recipe
end

noncomputable section
namespace VelocityDetection.Effective.Expr
open Set Function
open scoped BigOperators Topology
variable {n : ℕ}

def activeSum {N b B H : ℕ} (hb : 0 < b)
    (table : Fin N → Fin b → Option (Stacks.Rule (Fin N) b))
    (f : History.Active hb table B H → Expr n) : Expr n :=
  sumFin N (fun s => sumFin B (fun l => sumFin B (fun r => sumFin H (fun h =>
    if hp : (Stacks.lookup hb table (History.config (s,l,r,h)).tape).isSome then
      f ⟨(s,l,r,h),hp⟩ else 0))))

end VelocityDetection.Effective.Expr
end

noncomputable section
namespace VelocityDetection.Effective.ArrayRecipe
open Set Function
open scoped BigOperators Topology
open _root_.OAI.VelocityDetection.Effective.Expr Stacks
variable {N b : ℕ} (hN : 0 < N) (hb : 0 < b)
  (table : Fin N → Fin b → Option (Rule (Fin N) b)) (m : ℕ)

abbrev Code := Expr 5

def K (N b m : ℕ) : ℕ := N * capacity b (m+1) 0 ^ 2

def D (N b : ℕ) : ℕ := b^2 * History.radix N b

def radius (N b m n : ℕ) : Code :=
  .rat (1024*3000*(4*(D N b))*(K N b m*D N b+2)*(4*D N b)^n) * (1+.var 0)

def spacing (N b m n : ℕ) : Code := 16*radius N b m n

def duration (N b m n : ℕ) : Code :=
  spacing N b m (n+1) * .rat (K N b m*D N b^(n+1)+2)

def start (N b m : ℕ) : ℕ → Code
  | 0 => 1
  | n+1 => start N b m n+duration N b m n

def sign (c : History.Configuration N) : ℚ :=
  if (lookup hb table c.tape).isNone then 1 else -1

abbrev Instruction (n : ℕ) := History.Active hb table (capacity b (m+1) n) (History.radix N b^n)

def path (n : ℕ) (c : Instruction hb table m n) : Fin 2 → Code :=
  Recipe.center (start N b m n) (duration N b m n) (spacing N b m n)
    (spacing N b m (n+1)) (.rat (sign hb table (History.target hb table c)))
    (History.sourceAddress hb table c) (History.targetAddress hb table c) (.var 1)

def gate (n : ℕ) (c : Instruction hb table m n) : Fin 2 → Code :=
  Recipe.gate (radius N b m n) (path hb table m n c)
    (fun i => (path hb table m n c i).diff 1) ![.var 2,.var 3]

def stage (n : ℕ) (i : Fin 2) : Code :=
  activeSum hb table (fun c : Instruction hb table m n => gate hb table m n c i)

def field (L : ℕ) (i : Fin 2) : Code := sumFin L (fun n => stage hb table m n i)

end VelocityDetection.Effective.ArrayRecipe
end

noncomputable section
namespace VelocityDetection.Effective.ChartRecipe
open Set Function ArrayRecipe
open scoped BigOperators Topology
open VelocityDetection.Effective.Expr
variable {N b : ℕ} (hN : 0 < N) (hb : 0 < b)
  (table : Fin N → Fin b → Option (Stacks.Rule (Fin N) b)) (m : ℕ)

def scale (N b m P : ℕ) : ℚ := (1024*((K N b m:ℚ)*(D N b:ℚ)^(P+1)+4))⁻¹

def radius (N b m P : ℕ) : ℚ := scale N b m P/16

def targetHeight (P n : ℕ) (c : Instruction hb table m n) : ℚ :=
  if ArrayRecipe.sign hb table (History.target hb table c) = 1 then -(7/16) else -scale N b m P

def path (P n : ℕ) (c : Instruction hb table m n) : Fin 2 → Code :=
  letI := neZeroFive
  fun i =>
    .rat (![1/4,1/2] i) + Recipe.center (.rat n) 1 (.rat (scale N b m P)) (.rat (scale N b m P))
      (.rat (targetHeight hb table m P n c/scale N b m P))
      (History.sourceAddress hb table c) (History.targetAddress hb table c) (.var 1) i

def gate (P n : ℕ) (c : Instruction hb table m n) : Fin 2 → Code :=
  letI := neZeroFive
  Recipe.gate (.rat (radius N b m P)) (path hb table m P n c)
    (fun i => (path hb table m P n c i).diff 1) ![.var 2,.var 3]

def stage (P n : ℕ) (i : Fin 2) : Code :=
  activeSum hb table (fun c : Instruction hb table m n => gate hb table m P n c i)

def prefixCode (P : ℕ) (i : Fin 2) : Code := sumFin P (fun n => stage hb table m P n i)

def duration (N b m B k : ℕ) : Code :=
  letI := neZeroFive
  .rat ((1/16)*(1/2:ℚ)^k) /
    (3*(1+.var 0*.rat (2*(B:ℚ)/(radius N b m (k+1))^2)))

def localTime (N b m B k : ℕ) : Code :=
  letI := neZeroFive
  (.var 1-.rat (k+1))/duration N b m B k

def weight (N b m B k : ℕ) : Code :=
  Recipe.step (8*localTime N b m B k)-Recipe.step (8*localTime N b m B k-.rat 7)

def clock (N b m B k : ℕ) : Code := .rat (k+1)*
  (Recipe.step (8*localTime N b m B k-1)-Recipe.step (8*localTime N b m B k-.rat 5))

def rawField (B k : ℕ) (i : Fin 2) : Code :=
  letI := neZeroFive
  (clock N b m B k).diff 1 * (prefixCode hb table m (k+1) i).subst
    ![.var 0,clock N b m B k,.var 2,.var 3,.var 4]

def initial (N b m P q : ℕ) : Fin 2 → Code :=
  ![.rat (1/4+scale N b m P*q),.rat (1/2-scale N b m P)]

def rawSource (B q k : ℕ) : Code :=
  letI := neZeroFive
  (weight N b m B k).diff 1 *
    Recipe.packet (.rat (radius N b m (k+1)))
      (fun i => (![.var 2,.var 3] i)-initial N b m (k+1) q i)

end VelocityDetection.Effective.ChartRecipe
end

noncomputable section
namespace VelocityDetection.Effective
open Set Function
open scoped Topology BigOperators
open _root_.OAI.VelocityDetection.Effective.Expr ArrayRecipe

def periodize (R : ℕ) (e : Code) : Code :=
  letI := neZeroFive
  sumFin (2*R+1) (fun i => sumFin (2*R+1) (fun j =>
    e.subst ![.var 0,.var 1,.var 2-.rat ((i:ℚ)-R),.var 3-.rat ((j:ℚ)-R),.var 4]))

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.ChartRecipe
open Set Function
open scoped Topology BigOperators
open _root_.OAI.VelocityDetection.Effective.Expr ArrayRecipe
variable {N b : ℕ} (hN : 0 < N) (hb : 0 < b)
  (table : Fin N → Fin b → Option (Stacks.Rule (Fin N) b)) (m : ℕ)

def fieldBlock (B R k : ℕ) (i : Fin 2) : Code := periodize R (rawField hb table m B k i)

def sourceBlock (N b m B q R k : ℕ) : Code := periodize R (rawSource (N:=N) (b:=b) m B q k)

def field (B R L : ℕ) (i : Fin 2) : Code := sumFin L (fun k => fieldBlock hb table m B R k i)

def source (N b m B q R L : ℕ) : Code := sumFin L (fun k => sourceBlock N b m B q R k)

end VelocityDetection.Effective.ChartRecipe
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped Topology BigOperators ContDiff
open VelocityDetection.Effective.Expr ArrayRecipe

def residualCode (a : Fin 2 → Code) (i : Fin 2) : Code :=
  letI := neZeroTwo
  letI := neZeroFive
  (a i).diff 1 + a 0*(a i).diff 2 + a 1*(a i).diff 3 -
    .var 0*((((a i).diff 2).diff 2)+(((a i).diff 3).diff 3))

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.ArrayRecipe
open Set Filter Function Turing
open scoped Topology BigOperators ContDiff
open VelocityDetection.Effective.Expr ArrayRecipe

def initialCode (N b m q : ℕ) : Fin 2 → Code :=
  ![spacing N b m 0 * .rat q,-spacing N b m 0]

def source (N b m q : ℕ) : Code :=
  letI := neZeroFive
  Recipe.impulse (.var 1) (initialCode N b m q) ![.var 2,.var 3]

end VelocityDetection.Effective.ArrayRecipe
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function Turing
open scoped Topology BigOperators ContDiff
open VelocityDetection.Effective.Expr ArrayRecipe

noncomputable def forceFunction (f : ℝ → VectorField 3) (i : Fin 3) (x : Fin 5 → ℝ) : ℝ :=
  letI := neZeroFive
  f (x 0) (x 1) ![x 2,x 3,x 4] i

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.MachineRecipe
open Set Filter Function Turing
open scoped Topology BigOperators ContDiff
open VelocityDetection.Effective.Expr ArrayRecipe
variable {b N : ℕ} [NeZero b] [NeZero N]

inductive Domain where | torus | cylinder
  deriving DecidableEq, Repr

def field (d : Domain) (B R L : ℕ) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) (i : Fin 2) : Code := match d with
  | .torus => ChartRecipe.field (NeZero.pos b) (MachineHistory.table M) w.length B R L i
  | .cylinder => ArrayRecipe.field (NeZero.pos b) (MachineHistory.table M) w.length L i

def source (d : Domain) (B R L : ℕ) (w : List (Fin b)) : Code := match d with
  | .torus => ChartRecipe.source (N+1) b w.length B (MachineTorus.initialAddress (N:=N) w) R L
  | .cylinder => ArrayRecipe.source (N+1) b w.length (MachineTorus.initialAddress (N:=N) w)

def force (d : Domain) (B R L : ℕ) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) (i : Fin 3) : Code :=
  letI := neZeroTwo
  ![residualCode (field d B R L M w) 0,residualCode (field d B R L M w) 1,
    source (N:=N) d B R L w] i

end VelocityDetection.Effective.MachineRecipe
end

noncomputable section
namespace VelocityDetection.Effective.MachineRecipe
open Set Filter Function Turing
open scoped Topology ContDiff BigOperators
variable {b N : ℕ} [NeZero b] [NeZero N]

def timeCutoff (q : Fin 5 → ℕ → ℚ) : ℕ :=
  letI := neZeroFive
  ⌈q 1 0+2⌉₊

def spaceCutoff (q : Fin 5 → ℕ → ℚ) : ℕ :=
  letI := neZeroFive
  ⌈|q 2 0|+|q 3 0|+3⌉₊

def runTrial (d : Domain) (B : ℕ) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) (i : Fin 3) (is : List (Fin 5)) (q : Fin 5 → ℕ → ℚ)
    (ε : ℚ) (k : ℕ) : Option ℚ :=
  trial (force d B (spaceCutoff q) (timeCutoff q) M w i) is q ε k

end VelocityDetection.Effective.MachineRecipe
end

noncomputable section
namespace VelocityDetection.Effective
open Set Filter Function
open scoped Topology BigOperators

structure RationalBox (n : ℕ) where
  lower : Fin n → ℚ
  upper : Fin n → ℚ
  ordered : ∀ i, lower i ≤ upper i

end VelocityDetection.Effective
end

noncomputable section
namespace VelocityDetection.Effective.RationalBox
open Set Filter Function
open scoped Topology BigOperators
variable {n : ℕ} (Q : RationalBox n)

def carrier : Set (Fin n → ℝ) := Icc (fun i => (Q.lower i:ℝ)) (fun i => (Q.upper i:ℝ))

def cell (k : ℕ) (j : Fin n → Fin (k+2)) (i : Fin n) : Ball :=
  ⟨Q.lower i+(Q.upper i-Q.lower i)*((j i:ℕ):ℚ)/(k+1),
    (Q.upper i-Q.lower i)/(k+1)⟩

def boundTrial (e : Expr n) (is : List (Fin n)) (k : ℕ) : Option ℚ :=
  if ∀ j : Fin n → Fin (k+2), (e.jet is).safe (Q.cell k j) k = true then
    some (∑ j : Fin n → Fin (k+2),
      (|((e.jet is).round (Q.cell k j) k).center| + |((e.jet is).round (Q.cell k j) k).radius|))
  else none

end VelocityDetection.Effective.RationalBox
end

noncomputable section
namespace VelocityDetection.Effective.MachineRecipe
open Set Function Turing
variable {b N : ℕ} [NeZero b] [NeZero N]

def boxTimeCutoff (Q : RationalBox 5) : ℕ :=
  letI := neZeroFive
  ⌈Q.upper 1+1⌉₊

def boxSpaceCutoff (Q : RationalBox 5) : ℕ :=
  letI := neZeroFive
  ⌈|Q.lower 2|+|Q.upper 2|+|Q.lower 3|+|Q.upper 3|+2⌉₊

def runBoundTrial (d : Domain) (B : ℕ) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) (i : Fin 3) (is : List (Fin 5)) (Q : RationalBox 5) (k : ℕ) : Option ℚ :=
  Q.boundTrial (force d B (boxSpaceCutoff Q) (boxTimeCutoff Q) M w i) is k

end VelocityDetection.Effective.MachineRecipe
end

noncomputable section
namespace VelocityDetection.Effective.MachineRecipe
open Turing

structure Program (b N : ℕ) [NeZero b] [NeZero N] where
  derivativeBound : ℕ
  table : TM0.Machine (Fin b) (Fin N)
  input : List (Fin b)

def compile {b N : ℕ} [NeZero b] [NeZero N] (B : ℕ) (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    Program b N := ⟨B,M,w⟩

end VelocityDetection.Effective.MachineRecipe
end

noncomputable section
namespace VelocityDetection.Effective.MachineRecipe.Program
open Turing
variable {b N : ℕ} [NeZero b] [NeZero N]

def valueTrial (P : Program b N) (d : Domain) (i : Fin 3) (is : List (Fin 5))
    (q : Fin 5 → ℕ → ℚ) (ε : ℚ) (k : ℕ) : Option ℚ :=
  runTrial d P.derivativeBound P.table P.input i is q ε k

def boundTrial (P : Program b N) (d : Domain) (i : Fin 3) (is : List (Fin 5))
    (Q : RationalBox 5) (k : ℕ) : Option ℚ :=
  runBoundTrial d P.derivativeBound P.table P.input i is Q k

noncomputable def evaluate (P : Program b N) (d : Domain) (i : Fin 3) (is : List (Fin 5))
    (q : Fin 5 → ℕ → ℚ) (ε : ℚ) : Part ℚ := Nat.rfindOpt (P.valueTrial d i is q ε)

noncomputable def derivativeBounds (P : Program b N) (d : Domain) (i : Fin 3)
    (is : List (Fin 5)) (Q : RationalBox 5) : Part ℚ := Nat.rfindOpt (P.boundTrial d i is Q)

def Represents (P : Program b N) (d : Domain) (F : ℝ → VectorField 3) : Prop :=
  letI := neZeroFive
  (∀ (i : Fin 3) (is : List (Fin 5)) (q : Fin 5 → ℕ → ℚ) (x : Fin 5 → ℝ),
    Names q x → 0 < x 0 → ∀ ε : ℚ, 0 < ε →
      (P.evaluate d i is q ε).Dom ∧
      ∀ r ∈ P.evaluate d i is q ε,
        |mixedD is (forceFunction F i) x-(r:ℝ)| ≤ (ε:ℝ)) ∧
  (∀ (i : Fin 3) (is : List (Fin 5)) (Q : RationalBox 5), 0 < Q.lower 0 →
    (P.derivativeBounds d i is Q).Dom ∧
    ∀ C ∈ P.derivativeBounds d i is Q, 0 ≤ C ∧
      ∀ x ∈ Q.carrier, |mixedD is (forceFunction F i) x| ≤ (C:ℝ))

end VelocityDetection.Effective.MachineRecipe.Program
end

noncomputable section
namespace VelocityDetection.Effective
open Turing

def ComputableReal (x : ℝ) : Prop :=
  ∃ q : ℕ → ℚ, Computable q ∧ ∀ k, |x-(q k:ℝ)| ≤ (accuracy k:ℝ)

end VelocityDetection.Effective
end

end OAI


