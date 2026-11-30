-- Prove2me | Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec
-- name    : RecoveryStorage3SUM_VSpec
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:00:23.437696+00:00
-- url     : https://prove2.me/theorems/4bc92866-2d4c-4bd1-a111-bfd9c9b15a00
-- title:
--   Specification of the rational-$\varepsilon$ preprocessed 3SUM data structure
-- statement:
--   This file specifies, as pure integer-valued objects, the data structure of Theorem 1.1 for a rational tradeoff exponent $\varepsilon=a/c\in[0,1/2]$.
--
--   1. **Parameters.** With $\lg n=\lfloor\log_2(n+2)\rfloor+1$ and the integer roots $\mathrm{root}(n,u,v)=\lfloor n^{u/v}\rfloor$, the construction uses the heavy threshold $\tau=\max(1,\lfloor n^{(c-2a)/2c}\rfloor)\lg^2 n$ (so $\delta=1/2-\varepsilon$), $L=6\tau$ parts, a sample of size $s=\min(3\lfloor n^{(c+2a)/2c}\rfloor,n)$, prime range $[R_p,2R_p)$ with $R_p=\lfloor n^{(3c+2a)/2c}\rfloor\lg^3n$, load threshold $\theta=2n^2\lg^2n$, $K=c_K\lg n$ partitions, $J=c_J\lg n$ runs, at most $c_A\lg n$ attempts per run, and inversion time $T=\max(1,\lfloor n^{2a/c}\rfloor)$.
--   2. **Preprocessing law.** The stored object is described by an adaptive coin sampler whose draws are, in order, the coin instructions of the preprocessing program: a Fisher–Yates prefix gives the sample $R$; each attempt draws a uniform prime of $[R_p,2R_p)$ and $K$ balanced partitions (a Fisher–Yates shuffle of $A$ cut into the $L$ residue classes of positions, labelled by a shuffle of $[L]$); attempts are repeated until the load check passes; finally the coins of the $JKL$ Fiat–Naor structures are drawn. Inputs with $n\le n_0$ use a brute-force mode.
--   3. **Answers.** `targetAns` is Algorithm 3: for a target $c$ and every run $j$, $z_j(c)=\mathrm{cong}_j(c\bmod p_j)-|\{(a,b)\in\mathrm{out}_j\cap(A'\times B'):a+b\neq c\}|$, where $\mathrm{out}_j$ is the output of Recover (Algorithm 2) with the Fiat–Naor inverters and reading cap $L$; the answer is yes iff $\min_j z_j(c)>0$.
--   4. **Layout and invariants.** `storedWords` lists the stored words (header, sorted $B$, $R$, and per run the prime, the sorted parts and the Fiat–Naor tables); `WFStored` is the invariant satisfied by every outcome; `GoodSt` is the event that every legal target is answered correctly.
--
--   The heavy-value check of line 2 of Algorithm 1 is omitted: it only affects correctness, whose failure probability is bounded separately.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3 (Algorithms 1–3, pp.6–9) and §5.1 (parameter choice, p.13)

import Mathlib
import Definitions.hex_e6.hex_93.Def_MatroidSensOracle_WordRAM
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_59.hex_01.Def_RecoveryStorage3SUM_Adaptive_Construction
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param
import Definitions.hex_07.hex_36.Def_RecoveryStorage3SUM_FNLayout
import Definitions.hex_a8.hex_e2.Def_RecoveryStorage3SUM_Sampler

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler

/-!
# Specification of the rational-ε data structure (Theorem 1.1, ε = a/c)

Carmel, Kosoburd, Krauthgamer, *Recovery Beats Storage*, §3 (Algorithms 1–3) and §5.1.

Everything here is a pure, integer-valued function of the input lists and of the coin draws.
* `Cfg` fixes `ε = a/c` and the constants `cK, cJ, cA` (repetition counts), `D` (FN failure
  exponent) and `n0` (inputs with `n ≤ n0` use the brute-force mode).
* `prepSampler cfg as bs` is the law of the stored object, written as an adaptive coin sampler whose
  draws are, in order, exactly the coin instructions of the host preprocessing program.
* `storedWords` is the stored word layout, `targetAns` the per-target answer of the query
  (Algorithm 3), `GoodSt` the success event, `WFStored` the support invariant.
-/

/-- The constants of the construction. `ε = a / c`. -/
structure Cfg where
  a : ℕ
  c : ℕ
  cK : ℕ
  cJ : ℕ
  cA : ℕ
  D : ℕ
  n0 : ℕ

/-- `lg n = ⌊log₂ (n + 2)⌋ + 1 ≥ 1`. -/
def lg (n : ℕ) : ℕ := Nat.log 2 (n + 2) + 1

/-- Load-check threshold `θ = 2 n² lg²`. -/
def theta (n : ℕ) : ℕ := 2 * n ^ 2 * lg n ^ 2

/-- `⌊x^{1/v}⌋` for `v ≥ 1`: the largest `r ≤ x` with `r^v ≤ x`. -/
def iroot (x v : ℕ) : ℕ := Nat.findGreatest (fun r => r ^ v ≤ x) x

/-- `⌊n^{u/v}⌋` (for `v ≥ 1`). -/
def rootP (n u v : ℕ) : ℕ := iroot (n ^ u) v

namespace Cfg

variable (cfg : Cfg) (n : ℕ)

/-- Heavy threshold `τ = max(1, ⌊n^{(c-2a)/2c}⌋) · lg²`  (`δ = 1/2 - ε`). -/
def tau : ℕ := max 1 (rootP n (cfg.c - 2 * cfg.a) (2 * cfg.c)) * lg n ^ 2

/-- Number of parts `L = 6τ`. -/
def L : ℕ := 6 * cfg.tau n

/-- Sample size `s = min(3 ⌊n^{(c+2a)/2c}⌋, n)`. -/
def s : ℕ := min (3 * rootP n (cfg.c + 2 * cfg.a) (2 * cfg.c)) n

/-- Lower end of the prime range `Rp = ⌊n^{(3c+2a)/2c}⌋ · lg³`. -/
def Rp : ℕ := rootP n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c) * lg n ^ 3

/-- Partitions per run. -/
def K : ℕ := cfg.cK * lg n

/-- Runs. -/
def J : ℕ := cfg.cJ * lg n

/-- Attempt cap per run. -/
def NA : ℕ := cfg.cA * lg n

/-- FN query-time parameter `T = max(1, ⌊n^{2a/c}⌋)`. -/
def T : ℕ := max 1 (rootP n (2 * cfg.a) cfg.c)

lemma lg_pos : 0 < lg n := Nat.succ_pos _

lemma tau_pos : 0 < cfg.tau n :=
  Nat.mul_pos (lt_of_lt_of_le Nat.one_pos (le_max_left _ _)) (pow_pos (lg_pos n) 2)

lemma L_pos : 0 < cfg.L n := Nat.mul_pos (by norm_num) (cfg.tau_pos n)

end Cfg

/-! ### Generic samplers -/

/-- Swap positions `i` and `j` of a list of integers. -/
def swapL (l : List ℤ) (i j : ℕ) : List ℤ := (l.set i (l.getD j 0)).set j (l.getD i 0)

/-- `k` in-place Fisher–Yates steps from position `t`: step `t` draws `v < |l| - t` and swaps
positions `t` and `t + v`. -/
def fySteps : ℕ → List ℤ → ℕ → Sampler (List ℤ)
  | 0, l, _ => .ret l
  | k + 1, l, t => .draw (l.length - t) fun v => fySteps k (swapL l t (t + v)) (t + 1)

/-- The sample `R`: the first `s` entries after `s` Fisher–Yates steps on the input order of `A`. -/
def sampleR (s : ℕ) (as : List ℤ) : Sampler (List ℤ) := (fySteps s as 0).map (List.take s)

/-- The label of `a` for the shuffle `σ` of `A` and the shuffle `ρ` of the labels: `a` sits at
position `t` of `σ` and gets label `ρ[t mod L]`. -/
def labelOf (L : ℕ) (hL : 0 < L) (σ ρ : List ℤ) (a : ℤ) : Fin L :=
  ⟨(ρ.getD (σ.idxOf a % L) 0).toNat % L, Nat.mod_lt _ hL⟩

/-- A balanced partition of `A = as.toFinset` into `L` labelled parts: a full Fisher–Yates
shuffle `σ` of `as`, then a full Fisher–Yates shuffle `ρ` of `[0, L)`; see `labelOf`. -/
def partS (as : List ℤ) (L : ℕ) (hL : 0 < L) : Sampler (as.toFinset → Fin L) :=
  (fySteps as.length as 0).bind fun σ =>
    (fySteps L ((List.range L).map fun i => (i : ℤ)) 0).map fun ρ =>
      fun a => labelOf L hL σ ρ a.1

/-- `K` independent draws of `s`, in the order `0, 1, …, K-1`. -/
def vecS {β : Type} : (K : ℕ) → Sampler β → Sampler (Fin K → β)
  | 0, _ => .ret Fin.elim0
  | K + 1, s => s.bind fun x => (vecS K s).map fun f => Fin.cons x f

/-- The primes in `[Rp, 2Rp)` in increasing order. -/
def primesIn (Rp : ℕ) : List ℕ := (List.range' Rp Rp).filter fun p => decide (Nat.Prime p)

/-- A uniform prime in `[Rp, 2Rp)`: a uniform index into `primesIn Rp`. -/
def primeS (Rp : ℕ) : Sampler ℕ := .draw (primesIn Rp).length fun v => .ret ((primesIn Rp).getD v 0)

/-- One attempt (line 5 of Algorithm 1): the prime, then the `K` partitions. -/
def attemptS (as : List ℤ) (Rp K L : ℕ) (hL : 0 < L) :
    Sampler (ℕ × (Fin K → as.toFinset → Fin L)) :=
  (primeS Rp).bind fun p => (vecS K (partS as L hL)).map fun πs => (p, πs)

open Classical in
/-- Rejection sampling capped at `m` attempts: `none` if all attempts fail `ok`. -/
noncomputable def retry {β : Type} (s : Sampler β) (ok : β → Prop) : ℕ → Sampler (Option β)
  | 0 => .ret none
  | m + 1 => s.bind fun x => if ok x then .ret (some x) else retry s ok m

/-- `J` runs of `s` in order, stopping with `none` at the first failed run. -/
def seqOpt {β : Type} : (J : ℕ) → Sampler (Option β) → Sampler (Option (Fin J → β))
  | 0, _ => .ret (some Fin.elim0)
  | J + 1, s => s.bind fun o => match o with
    | none => .ret none
    | some x => (seqOpt J s).map (Option.map fun f => Fin.cons x f)

/-- Coin blocks: for each index `x` of the list in order, `len x` values uniform on `[P x]`.
The block of `x` is returned as the function `t ↦ v_t` for `t < len x`, `0` beyond; indices not in
the list get `0`. -/
def blocksS {ι : Type} [DecidableEq ι] (len P : ι → ℕ) : List ι → Sampler (ι → ℕ → ℕ)
  | [] => .ret fun _ _ => 0
  | x :: xs => (Sampler.uniformVec (len x) (P x)).bind fun v =>
      (blocksS len P xs).map fun dr =>
        Function.update dr x fun t => if h : t < len x then v ⟨t, h⟩ else 0

/-! ### The FN structures of a run -/

/-- The order `(j, k, i)` (lexicographic) in which the FN structures are built. -/
def fnOrder (J K L : ℕ) : List (Fin J × Fin K × Fin L) :=
  (List.finRange J).flatMap fun j => (List.finRange K).flatMap fun k =>
    (List.finRange L).map fun i => (j, k, i)

/-- The padded self-map `G_i^{(k)}` of `[2p]` for the attempt `x = (p, π)`. -/
noncomputable def gMap {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (x : ℕ × (Fin K → A → Fin L))
    (k : Fin K) (i : Fin L) : ℕ → ℕ :=
  paddedMap (part (x.2 k) i) B R x.1

/-- The FN parameters of structure `x = (j, k, i)`: `N = 2 p_j`, budget `T`, exponent `D`. -/
noncomputable def fnPr (cfg : Cfg) (n : ℕ) {A : Finset ℤ} {J K L : ℕ} (B R : Finset ℤ)
    (runs : Fin J → ℕ × (Fin K → A → Fin L)) (x : Fin J × Fin K × Fin L) : Params :=
  params (2 * (runs x.1).1) (cfg.T n) cfg.D (gMap B R (runs x.1) x.2.1 x.2.2)

/-- The answer functions of the `KL` FN structures of run `j`, built from the coin values `dr`. -/
noncomputable def invOf (cfg : Cfg) (n : ℕ) {A : Finset ℤ} {J K L : ℕ} (B R : Finset ℤ)
    (runs : Fin J → ℕ × (Fin K → A → Fin L)) (dr : Fin J × Fin K × Fin L → ℕ → ℕ) (j : Fin J) :
    Fin K → Fin L → ℕ → Option ℕ :=
  fun k i => fnQuery (2 * (runs j).1) (cfg.T n) cfg.D (gMap B R (runs j) k i) (dr (j, k, i))

/-! ### The stored object -/

/-- The stored object: brute-force mode (`n ≤ n0`), failure (attempt cap exhausted), or the
structure: the sample `R` (as drawn), `J` accepted attempts, and the FN coin values of every
structure `(j, k, i)`. -/
inductive Stored (A : Finset ℤ) (J K L : ℕ) : Type where
  | brute : Stored A J K L
  | fail : Stored A J K L
  | ok (Rl : List ℤ) (runs : Fin J → ℕ × (Fin K → A → Fin L))
      (dr : Fin J × Fin K × Fin L → ℕ → ℕ) : Stored A J K L

/-- The law of the stored object (Algorithm 1 without the heavy check of line 2; the load check is
kept). Order of draws: `R`; then runs `j = 0, …, J-1`, each a capped loop of attempts; then the FN
coins of the structures in `fnOrder`. -/
noncomputable def prepSampler (cfg : Cfg) (as bs : List ℤ) :
    Sampler (Stored as.toFinset (cfg.J as.length) (cfg.K as.length) (cfg.L as.length)) :=
  if as.length ≤ cfg.n0 then .ret .brute else
  (sampleR (cfg.s as.length) as).bind fun Rl =>
    (seqOpt (cfg.J as.length)
        (retry (attemptS as (cfg.Rp as.length) (cfg.K as.length) (cfg.L as.length)
            (cfg.L_pos as.length))
          (LoadCheckP bs.toFinset Rl.toFinset (theta as.length)) (cfg.NA as.length))).bind
      fun o => match o with
        | none => .ret .fail
        | some runs =>
          (blocksS (fun x => numCoins (fnPr cfg as.length bs.toFinset Rl.toFinset runs x))
              (fun x => (fnPr cfg as.length bs.toFinset Rl.toFinset runs x).P)
              (fnOrder _ _ _)).map fun dr => .ok Rl runs dr

open Classical in
/-- The answer of the query for the target `c` with `A′, B′` (Algorithm 3): brute force in mode
`brute`; `no` after a failure; otherwise `yes` iff `z_j(c) > 0` for every run `j`. -/
noncomputable def targetAns (cfg : Cfg) (as bs : List ℤ) {J K L : ℕ}
    (st : Stored as.toFinset J K L) (A' B' : Finset ℤ) (c : ℤ) : Bool :=
  match st with
  | .brute => decide (∃ a ∈ A', ∃ b ∈ B', a + b = c)
  | .fail => false
  | .ok Rl runs dr => decide (∀ j : Fin J, 0 < zValue A' B' (runs j).1
      (recoverOutput bs.toFinset Rl.toFinset (toRun (runs j))
        (invOf cfg as.length bs.toFinset Rl.toFinset runs dr j) L (residue (runs j).1 c)) c)

/-- The stored words.
* `brute`: `[0, n] ++ as ++ bs`.
* `fail`: `[1]`.
* `ok`: header `[2, n, J, K, L, T, |R|]`, then `B` sorted, then `R` as drawn, then for every run
  `j`: its prime, the `KL` parts (each as its length followed by its sorted elements, `(k, i)`
  lexicographic), and the `KL` FN tables (each as its length followed by `storedList`). -/
noncomputable def storedWords (cfg : Cfg) (as bs : List ℤ) {J K L : ℕ}
    (st : Stored as.toFinset J K L) : List ℤ :=
  match st with
  | .brute => [0, (as.length : ℤ)] ++ as ++ bs
  | .fail => [1]
  | .ok Rl runs dr =>
    [2, (as.length : ℤ), (J : ℤ), (K : ℤ), (L : ℤ), (cfg.T as.length : ℤ), (Rl.length : ℤ)] ++
      bs.toFinset.sort (· ≤ ·) ++ Rl ++
      (List.finRange J).flatMap fun j =>
        [((runs j).1 : ℤ)] ++
          ((List.finRange K).flatMap fun k => (List.finRange L).flatMap fun i =>
            ((part ((runs j).2 k) i).card : ℤ) :: (part ((runs j).2 k) i).sort (· ≤ ·)) ++
          ((List.finRange K).flatMap fun k => (List.finRange L).flatMap fun i =>
            let ws := storedList (2 * (runs j).1) (cfg.T as.length) cfg.D
              (gMap bs.toFinset Rl.toFinset (runs j) k i) (dr (j, k, i))
            (ws.length : ℤ) :: ws)

/-- The support invariant of the stored object (what the query program and the space bound may
rely on). -/
def WFStored (cfg : Cfg) (as bs : List ℤ)
    (st : Stored as.toFinset (cfg.J as.length) (cfg.K as.length) (cfg.L as.length)) : Prop :=
  match st with
  | .brute => as.length ≤ cfg.n0
  | .fail => True
  | .ok Rl runs dr =>
    cfg.n0 < as.length ∧ Rl.length = cfg.s as.length ∧ Rl.Nodup ∧ (∀ x ∈ Rl, x ∈ as) ∧
      (∀ j, runs j ∈ passingAttemptsP as.toFinset bs.toFinset Rl.toFinset (cfg.Rp as.length)
        (theta as.length) (cfg.K as.length) (cfg.L as.length)) ∧
      ∀ x t, dr x t < (fnPr cfg as.length bs.toFinset Rl.toFinset runs x).P

/-- The success event: every target answer is right, for all `A′ ⊆ A`, `B′ ⊆ B` and all
polynomially bounded `c`. -/
def GoodSt (cfg : Cfg) (H κ : ℕ) (as bs : List ℤ) {J K L : ℕ} (st : Stored as.toFinset J K L) :
    Prop :=
  ∀ A' ⊆ as.toFinset, ∀ B' ⊆ bs.toFinset, ∀ c : ℤ, PolyBounded H κ as.length c →
    (targetAns cfg as bs st A' B' c = true ↔ ∃ a ∈ A', ∃ b ∈ B', a + b = c)

/-- The query output convention for the answer function `ans`: cell `0` holds `1` iff some target
is answered yes, cell `i + 1` holds the answer for the `i`-th target. -/
def AnswersAs {w : ℕ} (mQ : ℤ → BitVec w) (ans : ℤ → Bool) (cs : List ℤ) : Prop :=
  (mQ 0).toNat = (if cs.any ans then 1 else 0) ∧
    ∀ (i : ℕ) (c : ℤ), cs[i]? = some c → (mQ ((i : ℤ) + 1)).toNat = (if ans c then 1 else 0)

end RecoveryStorage3SUM.Variant


