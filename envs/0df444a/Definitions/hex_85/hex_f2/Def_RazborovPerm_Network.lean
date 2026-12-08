-- Prove2me | Definitions.hex_85.hex_f2.Def_RazborovPerm_Network
-- name    : RazborovPerm_Network
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:36.923756+00:00
-- url     : https://prove2.me/theorems/85f29eb9-e56e-5537-b0c9-8817b15fde13
-- title:
--   Monotone functional networks (2)–(3), the complexity $t(S)$ and $L^+_f$
-- statement:
--   A monotone functional network with $n$ inputs over variables $x_i$ ($i\in\iota$, $n=|\iota|$) consists of the $n$ variable inputs, the constant inputs $w_{n+1}=0$ and $w_{n+2}=1$, and gates $w_{n+3},\dots,w_t$; gate $w_i$ carries a label $\gamma(w_i)\in\{\vee,\&\}$ and reads two predecessors $w_{\alpha(i)},w_{\beta(i)}$ with $\alpha(i),\beta(i)<i$. A designated vertex $w^*$ is the output.
--
--   1. The functions $f(w_i)$ are defined by (3): $f(w_i)=x_i$ for the variable inputs, $f(w_{n+1})\equiv0$, $f(w_{n+2})\equiv1$, and $f(w_i)=f(w_{\alpha(i)})\vee f(w_{\beta(i)})$ or $f(w_{\alpha(i)})\,\&\,f(w_{\beta(i)})$ according to $\gamma(w_i)$.
--   2. $S$ realizes $f(w^*)$.
--   3. The complexity $t(S)$ is the number of all vertices: $n+2$ inputs plus the gates.
--   4. The monotone complexity is $L^+_f=\min\{t(S)\mid S\text{ realizes }f\}$.
--
--   **Formalization Note** A network is a straight-line program: gate $j$ reads any input or any gate numbered below $j$ (the vertex order of p. 486). A gate may read the same vertex twice and the output may be any vertex; this only enlarges the class of networks, so lower bounds over it imply the paper's. $L^+_f$ is an `sInf` over $\mathbb N$; the theorems of the mission quantify over realizing networks instead.
-- source:
--   Razborov, Math. Notes 37 (1985), Sec. 1, (2)–(3), p. 486

import Mathlib

set_option autoImplicit false

/-!
# Monotone functional networks and monotone complexity

Razborov, *Lower bounds on monotone complexity of the logical permanent*, Math. Notes 37 (1985),
Sec. 1, p. 486, (2)–(3).

A network with `n` inputs has the `n` variable inputs `w₁, …, wₙ`, the constant inputs
`w_{n+1} = 0`, `w_{n+2} = 1`, and gates `wᵢ` (`n + 3 ≤ i ≤ t`) labelled `∨` or `&`, each with two
predecessors of smaller index. Here the variables are indexed by a finite type `ι` (`n = card ι`)
and the network is a straight-line program: gate number `j` may read any input vertex or any gate
numbered below `j`. The complexity `t(S)` counts **every** vertex, the `n + 2` inputs included.
-/

namespace RazborovPerm

/-- The label `γ(w) ∈ {∨, &}` of a gate. -/
inductive GateOp
  | or
  | and
  deriving DecidableEq

/-- A vertex a gate may read, when `k` gates precede it: a variable input `wᵢ` (`i ∈ ι`), the
constant input `w_{n+1}` (`zero`), the constant input `w_{n+2}` (`one`), or one of the earlier
gates `gate j`, `j < k`. -/
inductive Src (ι : Type*) (k : ℕ)
  | var (i : ι)
  | zero
  | one
  | gate (j : Fin k)

/-- A monotone functional network (2) over the variables `ι`: `numGates` gates listed in a
topological order, gate `j` labelled `op j` with predecessors `left j`, `right j` among the
inputs and the gates `0, …, j − 1`, and a designated output vertex `w*`. -/
structure MonotoneNetwork (ι : Type*) where
  numGates : ℕ
  op : Fin numGates → GateOp
  left : (j : Fin numGates) → Src ι j.val
  right : (j : Fin numGates) → Src ι j.val
  output : Src ι numGates

namespace MonotoneNetwork

variable {ι : Type*}

/-- Value of a source vertex on the assignment `x`, given the values `g` of the earlier gates
((3) a)–c): `f(wᵢ) = xᵢ`, `f(w_{n+1}) ≡ 0`, `f(w_{n+2}) ≡ 1`). -/
def srcValue {k : ℕ} (x : ι → Bool) (g : Fin k → Bool) : Src ι k → Bool
  | .var i => x i
  | .zero => false
  | .one => true
  | .gate j => g j

/-- The value `f(w)(x)` at the gate `j` ((3) d)–e)). -/
def gateValue (S : MonotoneNetwork ι) (x : ι → Bool) (j : Fin S.numGates) : Bool :=
  let a := srcValue x (fun i : Fin j.val => S.gateValue x ⟨i.val, i.isLt.trans j.isLt⟩) (S.left j)
  let b := srcValue x (fun i : Fin j.val => S.gateValue x ⟨i.val, i.isLt.trans j.isLt⟩) (S.right j)
  match S.op j with
  | .or => a || b
  | .and => a && b
termination_by j.val

/-- The function `f(w*)` computed at the output vertex. -/
def eval (S : MonotoneNetwork ι) (x : ι → Bool) : Bool :=
  srcValue x (S.gateValue x) S.output

/-- `S` realizes `f`: `f(w*) = f` on every assignment. -/
def Realizes (S : MonotoneNetwork ι) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x, S.eval x = f x

/-- The complexity `t(S)`: the number of all vertices, i.e. the `n = card ι` variable inputs, the
two constant inputs and the gates. -/
def size [Fintype ι] (S : MonotoneNetwork ι) : ℕ :=
  Fintype.card ι + 2 + S.numGates

end MonotoneNetwork

/-- The monotone complexity `L⁺_f = min {t(S) | S realizes f}` (p. 486). (For a monotone `f` the
set is nonempty; the statements of this mission quantify over realizing networks instead of
using this infimum.) -/
noncomputable def monotoneComplexity {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) : ℕ :=
  sInf {t | ∃ S : MonotoneNetwork ι, S.Realizes f ∧ S.size = t}

end RazborovPerm


