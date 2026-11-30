-- Prove2me | Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline
-- name    : STOC2027BoolCSP_Approximation_Pipeline
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:00:04.999735+00:00
-- url     : https://prove2.me/theorems/8aae1aba-c674-4dd5-a482-8fa62b8f0354
-- title:
--   The finite-bit approximation pipeline of Theorem 1.1
-- statement:
--   The finite-bit algorithm of Theorem 1.1 (Sections 2 and 7.4), written as explicit computable functions with its three numerical components left as parameters.
--
--   1. **Conjunction expansion (Section 2).** For a Boolean Max-$k$-CSP instance $I$ on variables $x_0,\dots,x_{n-1}$, a constraint $c$ (number $t$ in the constraint list) reading $r\le k$ distinct variables $U_c$ produces, for every accepting assignment $v\in\{0,1\}^{r}$ of $U_c$, the $2^{k-r}$ signed conjunctions
--   $$x_{U_c}=v,\qquad y_{t,v,1}=f_1,\ \dots,\ y_{t,v,k-r}=f_{k-r}\qquad (f\in\{0,1\}^{k-r}),$$
--   each with weight $w_c$, where the $y_{t,v,j}$ are fresh filler variables. The expanded instance `expandInst k I` lives on $n'=n+|I|\,2^k k$ variables, the first $n$ being the original ones. Since exactly one completion $f$ matches the filler values, every assignment has the same value in $I$ and in the expansion.
--
--   2. **Normalization (4).** `ConjInstance.val` is $\mathrm{val}_C(x)=\sum_C w_C\,\mathbf 1[C(x)]$, `totalWeight` is $W=\sum_C w_C$, and `normalize` divides every weight by $W$.
--
--   3. **Parameters (Section 7.4).** With $p=\max(0,\lceil\log_2(1/\varepsilon)\rceil)$ and $N=n'+1$:
--   $$\nu=\tau=\frac{\min(\varepsilon,1)}{2^{k+1}},\qquad \mu=\frac{\nu^2}{32N^3},\qquad b=8\,(\lfloor\log_2 N\rfloor+1+p+k+8),$$
--   and the random-bit polynomial $R(x)=8c(c+k+9)\,x^2$ with $c=1+k2^k$, evaluated at $x=1+L+p$.
--
--   4. **The pipeline.** `pipelineOut k solve factor samp I ε tape` expands and normalizes $I$ (outputting the all-false assignment if the total weight is $0$), computes $G=\mathrm{solve}(C,\nu)$, the score factor $\tilde A=\mathrm{factor}(N,B,\mu)$ of the shared block $B$ of $G$, the samples $\tilde Z_j=\mathrm{samp}(b,\text{bits }jb,\dots,jb+b-1\text{ of the tape})$ for $j<N$, the exact scores $\tilde S=\tilde A\tilde Z$, and outputs
--   $$x_i=\operatorname{sgn}(\tilde S_i)\operatorname{sgn}(\tilde S_0)\qquad (i<n),$$
--   signs with ties broken at $+1$.
--
--   **Formalization Note** `solve`, `factor` and `samp` are function parameters, so the same definition serves both the analytic guarantee (for any components meeting the specifications (32), Lemma 7.2 and Lemma 7.3) and the machine implementation. The factor accuracy $\mu=\nu^2/(32N^3)$ is smaller than the paper's $\gamma/2=\nu^2/(32N^2)$, which only changes $\log(1/\mu)$ by $O(\log N)$.
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (mission paper), Section 2 (conjunction expansion, pp. 5-6), equation (4), Section 7.4 (pp. 18-19, parameters and equations (37)-(38))

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP

namespace STOC2027BoolCSP.Approximation

/-! ## Section 2: conjunction expansion -/

/-- The distinct variables read by a constraint (repeated positions identified), in a fixed order. -/
def Constraint.distinctVars {n : ℕ} (c : Constraint n) : List (Fin n) :=
  (List.ofFn c.scope).dedup

/-- The assignment number `v < 2^r` (bit `i` of `v` is the value of the `i`-th distinct variable)
is accepted by the predicate of the constraint. -/
def Constraint.accepts {n : ℕ} (c : Constraint n) (v : ℕ) : Bool :=
  c.pred (fun j => Nat.testBit v (c.distinctVars.idxOf (c.scope j)))

/-- A raw conjunction: its variable list, its sign list (`true ↦ +1`), and its weight. -/
structure RawClause where
  vars : List ℕ
  signs : List Bool
  w : ℚ

/-- The private filler variable number `j < k` of the accepting input `v` of constraint `t`
(variables `0, …, n-1` are the original ones). -/
def fillerVar (n k t v j : ℕ) : ℕ := n + (t * 2 ^ k + v) * k + j

/-- Section 2: the conjunctions produced by constraint number `t`. With `r` its number of distinct
variables (`r ≤ k`), there is one conjunction for each accepting input `v < 2^r`, padded by `k - r`
private filler variables and replaced by all `2^{k-r}` signed completions `f`, each with the weight
of the constraint. A constraint with more than `k` distinct variables produces nothing. -/
def constraintRaw (n k t : ℕ) (c : Constraint n) : List RawClause :=
  let U := c.distinctVars
  let r := U.length
  if r ≤ k then
    (List.range (2 ^ r)).flatMap fun v =>
      if c.accepts v then
        (List.range (2 ^ (k - r))).map fun f =>
          { vars := U.map (fun x => x.val) ++
              (List.range (k - r)).map (fun j => fillerVar n k t v j)
            signs := (List.range r).map (Nat.testBit v) ++
              (List.range (k - r)).map (Nat.testBit f)
            w := c.weight }
      else []
  else []

/-- The raw conjunctions of constraints `t, t+1, …`. -/
def rawAux (n k : ℕ) : ℕ → List (Constraint n) → List RawClause
  | _, [] => []
  | t, c :: cs => constraintRaw n k t c ++ rawAux n k (t + 1) cs

/-- The number of variables of the expanded instance: the original `n` and `k` filler slots for
each pair (constraint, input number `v < 2^k`). Unused slots appear in no conjunction. -/
def expandedN (k : ℕ) (I : Instance) : ℕ := I.n + I.cons.length * 2 ^ k * k

/-- A raw conjunction becomes a signed `k`-conjunction on `Fin n'` when it lists `k` distinct
variables below `n'`. -/
def RawClause.toConj (n' k : ℕ) (r : RawClause) : Option (Conj n' k × ℚ) :=
  if h : r.vars.length = k ∧ r.vars.Nodup ∧ ∀ x ∈ r.vars, x < n' then
    some (⟨fun j => ⟨r.vars.get (Fin.cast h.1.symm j), h.2.2 _ (List.get_mem _ _)⟩,
      fun a b hab => by
        have h1 : r.vars.get (Fin.cast h.1.symm a) = r.vars.get (Fin.cast h.1.symm b) :=
          congrArg Fin.val hab
        exact Fin.cast_injective _ ((List.Nodup.get_inj_iff h.2.1).1 h1),
      fun j => r.signs.getD j false⟩, r.w)
  else none

/-- The list of conjunctions (with weights) of the expansion. -/
def expandList (k : ℕ) (I : Instance) : List (Conj (expandedN k I) k × ℚ) :=
  (rawAux I.n k 0 I.cons).filterMap (RawClause.toConj (expandedN k I) k)

/-- The conjunction expansion of Section 2 (Trevisan; Makarychev–Makarychev): an instance of
signed `k`-conjunctions on `n' = expandedN k I` variables, the first `n` of which are the original
variables, with the same (unnormalized) weights. -/
def expandInst (k : ℕ) (I : Instance) : ConjInstance k where
  n := expandedN k I
  M := (expandList k I).length
  clause := fun i => ((expandList k I).get i).1
  w := fun i => ((expandList k I).get i).2

theorem le_expandInst_n (k : ℕ) (I : Instance) : I.n ≤ (expandInst k I).n :=
  Nat.le_add_right _ _

namespace ConjInstance

variable {k : ℕ}

/-- Clause `c` is satisfied by the Boolean assignment `x`. -/
def sat (C : ConjInstance k) (x : Fin C.n → Bool) (c : Fin C.M) : Bool :=
  decide (∀ j, x ((C.clause c).vars j) = (C.clause c).sign j)

/-- The value `Σ_C w_C 1[C satisfied]` of an assignment of a conjunction instance. -/
noncomputable def val (C : ConjInstance k) (x : Fin C.n → Bool) : ℝ :=
  ∑ c, (C.w c : ℝ) * if C.sat x c then 1 else 0

/-- The total weight `W = Σ_C w_C`. -/
def totalWeight (C : ConjInstance k) : ℚ := ∑ c, C.w c

/-- Normalization (4): divide every weight by the total weight. -/
def normalize (C : ConjInstance k) : ConjInstance k :=
  { C with w := fun c => C.w c / C.totalWeight }

end ConjInstance

/-! ## Section 7.4: parameters, sampling layout and the finite-bit rounding -/

/-- The rational sign of a computed score, ties broken at `+1` (`true` means `+1`). -/
def signQ (s : ℚ) : Bool := decide (0 ≤ s)

/-- The assignment `x_i = sgn(S_i) sgn(S_0)` read off a score vector indexed by `e, d_1, …, d_n`. -/
def scoreAssign (n : ℕ) (S : Fin (n + 1) → ℚ) : Fin n → Bool :=
  fun i => signQ (S i.succ) == signQ (S 0)

/-- The real version of `scoreAssign`: `x_i = sgn(S_i) sgn(S_0)` with ties broken at `+1`. -/
noncomputable def scoreAssignR (n : ℕ) (S : Fin (n + 1) → ℝ) : Fin n → Bool :=
  fun i => ConjInstance.signB (S i.succ) == ConjInstance.signB (S 0)

/-- The shared block `B = (G_{ab})_{a,b ∈ {e, d_1, …, d_n}}` of a Gram matrix of (5). -/
def sharedBlock {α : Type} {n M : ℕ} (G : Matrix (Idx n M) (Idx n M) α) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) α :=
  fun a b => G (Sum.inl a) (Sum.inl b)

/-- Block `j` of `b` bits of the random tape (bits `j b, …, j b + b - 1`; missing bits read `false`). -/
def tapeBlock (tape : List Bool) (b j : ℕ) : Fin b → Bool :=
  fun i => tape.getD (j * b + i) false

/-- The rounding loss `ν = τ = min(ε,1) 2^{-k}/2` of Section 7.4. -/
def nuOf (k : ℕ) (ε : ℚ) : ℚ := min ε 1 / 2 ^ (k + 1)

/-- The factor accuracy `μ = ν²/(32 N³)` (the paper takes `μ = γ/2`, `γ = ν²/(16N²)`; the extra
factor `1/N` absorbs the cruder entrywise estimate used in the proof of (38)). -/
def muOf (ν : ℚ) (N : ℕ) : ℚ := ν ^ 2 / (32 * (N : ℚ) ^ 3)

/-- The number `b` of random bits per Gaussian sample: `8 (⌊log₂ N⌋ + 1 + p + k + 8)`, which
makes the per-sample coupling error `20 √b 2^{-b}` of Lemma 7.3 at most `ν²/(64 N³)`. -/
def sampleBits (k N p : ℕ) : ℕ := 8 * (Nat.size N + p + k + 8)

/-- The random-bit polynomial: `R = randPoly k (1 + L + p)` bits suffice for `N` samples of
`b` bits each. -/
noncomputable def randPoly (k : ℕ) : Polynomial ℕ :=
  Polynomial.C (8 * (1 + k * 2 ^ k) * ((1 + k * 2 ^ k) + k + 9)) * Polynomial.X ^ 2

/-- The complete algorithm of Theorem 1.1 with its three numerical components as parameters:
`solve` (a feasible near-optimal rational SDP solution, (32)), `factor` (a rational score factor,
Lemma 7.2) and `samp` (the `b`-bit Gaussian sampler, Lemma 7.3). On the request `(I, ε)` and the
random tape it expands and normalizes the instance, solves the relaxation to accuracy `ν`, factors
the shared block, draws `N = n' + 1` samples from consecutive `b`-bit tape blocks, computes
`S̃ = Ã Z̃` exactly, and outputs `x_i = sgn(S̃_i) sgn(S̃_0)` on the original `n` variables. -/
def pipelineOut (k : ℕ)
    (solve : (C : ConjInstance k) → ℚ → Matrix (Idx C.n C.M) (Idx C.n C.M) ℚ)
    (factor : (N : ℕ) → Matrix (Fin N) (Fin N) ℚ → ℚ → Matrix (Fin N) (Fin N) ℚ)
    (samp : (b : ℕ) → (Fin b → Bool) → ℚ)
    (I : Instance) (ε : ℚ) (tape : List Bool) : List Bool :=
  let C0 := expandInst k I
  if C0.totalWeight = 0 then List.replicate I.n false else
  let C := C0.normalize
  let ν := nuOf k ε
  let G := solve C ν
  let N := C.n + 1
  let At := factor N (sharedBlock G) (muOf ν N)
  let b := sampleBits k N (precBits ε)
  let Z : Fin N → ℚ := fun j => samp b (tapeBlock tape b j)
  let x := scoreAssign C.n (Matrix.mulVec At Z)
  List.ofFn fun i : Fin I.n => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (le_expandInst_n k I)⟩

end STOC2027BoolCSP.Approximation


