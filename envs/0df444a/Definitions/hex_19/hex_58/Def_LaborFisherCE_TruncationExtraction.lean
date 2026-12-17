-- Prove2me | Definitions.hex_19.hex_58.Def_LaborFisherCE_TruncationExtraction
-- name    : LaborFisherCE_TruncationExtraction
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:02.656062+00:00
-- url     : https://prove2.me/theorems/1958ade1-b089-51e4-b82b-dfc9d73c83ca
-- title:
--   Section 5.2: integer instances, their bit encoding, and the truncation-and-extraction procedure
-- statement:
--   **Instances** of Section 5.2 have natural-number unit utilities $v_{i\ell}$ and disutilities $c_{j\ell}$ and rational $B_i,E_j$, and satisfy the standing assumptions and Assumption 1.
--
--   **Encoding.** An instance is written as a bit string: the Elias-gamma codes of $n,m,k$, then of every $v_{i\ell}$ and $c_{j\ell}$ (row-major), then every $B_i,E_j$ as a rational (sign bit, Elias-gamma code of the absolute numerator and of the denominator). An output $(p,b,e)$ of rationals is encoded the same way.
--
--   **The procedure** (p. 17). Let $U=\max v_{i\ell}$, $D=\max c_{j\ell}$ and $L=\lceil k^2\log_2(UD)+\log_2U+\log_2D+2\log_2k+8\rceil$.
--   1. Round $\log v_{i\ell}$ and $\log c_{j\ell}$ down to $L$ binary digits. This gives the rounded instance $\tilde v_{i\ell}=\exp(\text{rounded }\log v_{i\ell})$ for $v_{i\ell}>0$ (else $0$) and $\tilde c_{j\ell}=\exp(\text{rounded }\log c_{j\ell})$.
--   2. Take an optimal solution $(b,e)$ of the rounded (Labor Market LP).
--   3–4. Take a price $\tilde p>0$ with $\sum_\ell\tilde p_\ell=1$ at which $(b,e)$ flows only on MBB/MPB edges of the rounded instance and whose graph $\tilde G(\tilde p)$ is connected (what Lemma 7's component scaling and the normalization produce).
--   5. With the last task $r$ as representative, choose for each other task $\ell$ a simple path $r-i_1-q_2-\dots-i_\tau-\ell$ in $\tilde G(\tilde p)$. Then $p$ solves system (19) with the original data: $p_\ell=t_\ell\,p_r$ with $t_\ell=\prod_s\nu_{i_sq_{s+1}}/\nu_{i_sq_s}$ ($\nu=v$ for users, $c$ for workers), and $\sum_\ell p_\ell=1$.
--   6. Output $(p,b,e)$.
--
--   `TEOutput I p b e` says that $(p,b,e)$ can be produced this way.
--
--   **Formalization Note** "Encode up to $L$ decimal bits" is read as $\lceil L\rceil$ binary digits, rounding down as in the proof of Claim 4 (p. 33). Steps 3–4 are described by the properties of their result (Lemma 7's conclusion) rather than by the scaling trajectory. Tasks are 0-based, so the representative $k$-th task is the index $r$ with $r+1=k$. Paths visit no task and no agent twice, as paths in a graph.
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, pp. 16–17, Section 5.2 (precision L, Claim 4, Lemmas 7–8, steps 1–6); pp. 33–35 (Appendix F.2–F.4, system (19), Lemma 10)

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_50.hex_b3.Def_LaborFisherCE_MBBGraph
import Definitions.hex_3f.hex_8d.Def_LaborFisherCE_LaborMarketLP

/-!
# The truncation-and-extraction procedure of Section 5.2, and the encoding of instances

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Section 5.2 (pp. 16–17: the
precision `L`, Claim 4, Lemmas 7–8, the six-step summary) and Appendix F.2–F.4 (pp. 33–35: the
rounding, the component scaling, the linear system (19), Claims 6–8, Lemma 10).

**Instances.** Section 5.2 works with integer utility data (proof of Lemma 10, p. 35: "`(v_iℓ)`
are integers"; `D ≥ 1`). `IntInstance` has natural-number unit utilities `v` and unit
disutilities `c` and rational budgets and earning requirements; `toLinear` is the real
`LinearMarket`.

**The procedure** (p. 17, steps 1–6) is described by the relation `TEOutput I p b e` ("`(p, b, e)`
is a possible output"):
1. `L := ⌈k² log₂(UD) + log₂ U + log₂ D + 2 log₂ k + 8⌉` with `U = max v_iℓ`, `D = max c_jℓ`;
   the LP coefficients `log v_iℓ`, `log c_jℓ` are rounded down to `L` binary digits
   (`roundDown`, proof of Claim 4, p. 33: "we are rounding down", `|log ṽ − log v| ≤ 2^{−L}`).
   The rounded instance has `ṽ_iℓ = exp(rounded log v_iℓ)` (`0` off `L(i)`),
   `c̃_jℓ = exp(rounded log c_jℓ)`.
2. `(b, e)` is an optimal solution of the rounded (Labor Market LP) (the min-cost flow problem).
3.–4. `p̃` is a positive price vector with `Σ_ℓ p̃_ℓ = 1` at which `(b, e)` flows only on
   MBB/MPB edges of the rounded instance and whose MBB/MPB graph `G̃(p̃)` is connected — the
   properties produced by the component scaling of Lemma 7 (p. 33) and the normalization.
5. With the task of largest index `r` (`r + 1 = k`) as representative, for every other task `ℓ`
   a simple path `r − i₁ − q₂ − ⋯ − i_τ − ℓ` in `G̃(p̃)` is chosen, and `p` solves the linear system
   (19) with the original data: `p_ℓ = t_ℓ p_r` with `t_ℓ = Π_s ν_{i_s q_{s+1}} / ν_{i_s q_s}`
   (`ν = v` for users, `c` for workers), and `Σ_ℓ p_ℓ = 1`.
6. The output is `(p, b, e)`.

**Encoding** (for "polynomial time" in Theorem 5). An instance is written as a bit string: the
Elias-gamma code of `n`, `m`, `k`, then every `v_iℓ` and `c_jℓ` (row-major, Elias-gamma), then
every `B_i` and `E_j` as rationals (sign bit, Elias-gamma of `|numerator|`, Elias-gamma of the
denominator). An output `(p, b, e)` of rationals is written the same way (its dimensions are
those of the input). The length of the code is within a constant factor of the usual binary
encoding length of the instance.
-/

namespace LaborFisherCE

open Finset

/-- A linear labor market with natural-number utility data and rational endowments
(Section 5.2). -/
structure IntInstance (n m k : ℕ) where
  /-- unit utilities -/
  v : Fin n → Fin k → ℕ
  /-- unit disutilities -/
  c : Fin m → Fin k → ℕ
  /-- budgets -/
  B : Fin n → ℚ
  /-- earning requirements -/
  E : Fin m → ℚ

/-- The real linear market of an instance. -/
def IntInstance.toLinear {n m k : ℕ} (I : IntInstance n m k) : LinearMarket n m k where
  v i ℓ := (I.v i ℓ : ℝ)
  c j ℓ := (I.c j ℓ : ℝ)
  B i := (I.B i : ℝ)
  E j := (I.E j : ℝ)

/-- The standing assumptions (pp. 8–9) and Assumption 1 for the instance. -/
def IntInstance.Valid {n m k : ℕ} (I : IntInstance n m k) : Prop :=
  I.toLinear.Standing ∧ I.toLinear.Assumption1

/-- Binary digits of a natural number, most significant first. -/
def binDigits (x : ℕ) : List Bool := (Nat.bits x).reverse

/-- Elias-gamma code of `x` (the code of `x + 1`): `len − 1` zeros, then the `len` binary digits
of `x + 1`. -/
def gammaCode (x : ℕ) : List Bool :=
  List.replicate ((binDigits (x + 1)).length - 1) false ++ binDigits (x + 1)

/-- Code of an integer: a sign bit, then the Elias-gamma code of its absolute value. -/
def intCode (z : ℤ) : List Bool := decide (z < 0) :: gammaCode z.natAbs

/-- Code of a rational in lowest terms: numerator, then denominator. -/
def ratCode (q : ℚ) : List Bool := intCode q.num ++ gammaCode q.den

/-- Concatenation of the codes of the entries of a vector, in index order. -/
def vecCode {k : ℕ} (f : Fin k → List Bool) : List Bool := (List.finRange k).flatMap f

/-- The bit-string encoding of an instance. -/
def IntInstance.encode {n m k : ℕ} (I : IntInstance n m k) : List Bool :=
  gammaCode n ++ gammaCode m ++ gammaCode k ++
    vecCode (fun i => vecCode fun ℓ => gammaCode (I.v i ℓ)) ++
    vecCode (fun j => vecCode fun ℓ => gammaCode (I.c j ℓ)) ++
    vecCode (fun i => ratCode (I.B i)) ++ vecCode (fun j => ratCode (I.E j))

/-- The bit-string encoding of an output `(p, b, e)`. -/
def encodeOutput {n m k : ℕ} (p : Fin k → ℚ) (b : Fin n → Fin k → ℚ) (e : Fin m → Fin k → ℚ) :
    List Bool :=
  vecCode (fun ℓ => ratCode (p ℓ)) ++ vecCode (fun i => vecCode fun ℓ => ratCode (b i ℓ)) ++
    vecCode (fun j => vecCode fun ℓ => ratCode (e j ℓ))

/-- `U = max_{i,ℓ} v_iℓ`. -/
def IntInstance.U {n m k : ℕ} (I : IntInstance n m k) : ℕ :=
  Finset.univ.sup fun q : Fin n × Fin k => I.v q.1 q.2

/-- `D = max_{j,ℓ} c_jℓ`. -/
def IntInstance.D {n m k : ℕ} (I : IntInstance n m k) : ℕ :=
  Finset.univ.sup fun q : Fin m × Fin k => I.c q.1 q.2

/-- The number of binary digits `⌈L⌉`, `L = k² log₂(UD) + log₂ U + log₂ D + 2 log₂ k + 8`. -/
noncomputable def IntInstance.precision {n m k : ℕ} (I : IntInstance n m k) : ℕ :=
  ⌈(k : ℝ) ^ 2 * Real.logb 2 ((I.U : ℝ) * I.D) + Real.logb 2 I.U + Real.logb 2 I.D +
      2 * Real.logb 2 k + 8⌉₊

/-- Round `r` down to `L` binary digits: `⌊2^L r⌋ / 2^L`. -/
noncomputable def roundDown (L : ℕ) (r : ℝ) : ℝ := (⌊(2 : ℝ) ^ L * r⌋ : ℝ) / 2 ^ L

/-- The rounded coefficient `log ṽ_iℓ` (meaningful for `v_iℓ > 0`). -/
noncomputable def IntInstance.logV {n m k : ℕ} (I : IntInstance n m k) (i : Fin n) (ℓ : Fin k) :
    ℝ :=
  roundDown I.precision (Real.log (I.v i ℓ))

/-- The rounded coefficient `log c̃_jℓ`. -/
noncomputable def IntInstance.logC {n m k : ℕ} (I : IntInstance n m k) (j : Fin m) (ℓ : Fin k) :
    ℝ :=
  roundDown I.precision (Real.log (I.c j ℓ))

/-- The rounded utility data `ṽ_iℓ = exp(log ṽ_iℓ)` for `v_iℓ > 0`, and `0` otherwise. -/
noncomputable def IntInstance.vR {n m k : ℕ} (I : IntInstance n m k) (i : Fin n) (ℓ : Fin k) : ℝ :=
  if 0 < I.v i ℓ then Real.exp (I.logV i ℓ) else 0

/-- The rounded disutility data `c̃_jℓ = exp(log c̃_jℓ)`. -/
noncomputable def IntInstance.cR {n m k : ℕ} (I : IntInstance n m k) (j : Fin m) (ℓ : Fin k) : ℝ :=
  Real.exp (I.logC j ℓ)

/-- `(b, e)` is an optimal solution of the rounded (Labor Market LP): costs `−log ṽ_iℓ` on
`L(i)` and `log c̃_jℓ`, the same constraints (steps 1–2). -/
def IntInstance.RoundedLPOptimal {n m k : ℕ} (I : IntInstance n m k) (b : Fin n → Fin k → ℝ)
    (e : Fin m → Fin k → ℝ) : Prop :=
  FlowOptimal I.toLinear.supp (fun i ℓ => if 0 < I.v i ℓ then -I.logV i ℓ else 0) I.logC
    I.toLinear.B I.toLinear.E b e

/-- Agent–task adjacency in the MBB/MPB graph of data `(v, c)` at prices `p`
(agents are users `⊕` workers). -/
def agentAdj {n m k : ℕ} (v : Fin n → Fin k → ℝ) (c : Fin m → Fin k → ℝ) (p : Fin k → ℝ) :
    Fin n ⊕ Fin m → Fin k → Prop
  | Sum.inl i, ℓ => IsMBB v p i ℓ
  | Sum.inr j, ℓ => IsMPB c p ℓ j

/-- The datum `ν_aq`: `v_iq` for a user `a = i`, `c_jq` for a worker `a = j`. -/
def agentData {n m k : ℕ} (v : Fin n → Fin k → ℝ) (c : Fin m → Fin k → ℝ) :
    Fin n ⊕ Fin m → Fin k → ℝ
  | Sum.inl i, ℓ => v i ℓ
  | Sum.inr j, ℓ => c j ℓ

/-- `steps = [(a₁, q₂), …, (a_τ, q_{τ+1})]` is a walk from task `q` to task `ℓ`: every agent
`a_s` is adjacent to the task before it and to the task after it. -/
def IsWalkFrom {A : Type} {k : ℕ} (adj : A → Fin k → Prop) : Fin k → List (A × Fin k) → Fin k → Prop
  | q, [], ℓ => q = ℓ
  | q, (a, q') :: rest, ℓ => adj a q ∧ adj a q' ∧ IsWalkFrom adj q' rest ℓ

/-- A path: a walk visiting no task and no agent twice. -/
def IsSimplePath {A : Type} {k : ℕ} (adj : A → Fin k → Prop) (q : Fin k)
    (steps : List (A × Fin k)) (ℓ : Fin k) : Prop :=
  IsWalkFrom adj q steps ℓ ∧ (q :: steps.map Prod.snd).Nodup ∧ (steps.map Prod.fst).Nodup

/-- The path product `t = Π_s ν_{a_s q_{s+1}} / ν_{a_s q_s}` (Lemma 8's proof, p. 33). -/
noncomputable def pathRatio {A : Type} {k : ℕ} (ν : A → Fin k → ℝ) : Fin k → List (A × Fin k) → ℝ
  | _, [] => 1
  | q, (a, q') :: rest => ν a q' / ν a q * pathRatio ν q' rest

/-- `(p, b, e)` is a possible output of the truncation-and-extraction procedure (p. 17, steps
1–6; see the module docstring). -/
def IntInstance.TEOutput {n m k : ℕ} (I : IntInstance n m k) (p : Fin k → ℝ)
    (b : Fin n → Fin k → ℝ) (e : Fin m → Fin k → ℝ) : Prop :=
  ∃ (pt : Fin k → ℝ) (r : Fin k) (P : Fin k → List ((Fin n ⊕ Fin m) × Fin k)),
    -- step 2: optimal for the rounded LP
    I.RoundedLPOptimal b e ∧
    -- steps 3–4: adjusted, normalized prices of the rounded instance with a connected graph
    (∀ ℓ, 0 < pt ℓ) ∧ ∑ ℓ, pt ℓ = 1 ∧
    (∀ i ℓ, 0 < b i ℓ → IsMBB I.vR pt i ℓ) ∧ (∀ j ℓ, 0 < e j ℓ → IsMPB I.cR pt ℓ j) ∧
    (mbbGraph I.vR I.cR pt).Connected ∧
    -- step 5: the linear system (19) with the original data along paths of `G̃(p̃)`
    r.val + 1 = k ∧
    (∀ ℓ, ℓ ≠ r → IsSimplePath (agentAdj I.vR I.cR pt) r (P ℓ) ℓ) ∧
    (∀ ℓ, ℓ ≠ r → p ℓ = pathRatio (agentData I.toLinear.v I.toLinear.c) r (P ℓ) * p r) ∧
    ∑ ℓ, p ℓ = 1

end LaborFisherCE


