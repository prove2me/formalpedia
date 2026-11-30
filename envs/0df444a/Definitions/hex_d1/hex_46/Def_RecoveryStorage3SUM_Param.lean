-- Prove2me | Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param
-- name    : RecoveryStorage3SUM_Param
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:19:03.564215+00:00
-- url     : https://prove2.me/theorems/d14696c8-01bf-4d95-b874-59c62dbf3a8f
-- title:
--   Parametric laws of the preprocessing with integer parameters
-- statement:
--   Parametric versions of the random laws of the preprocessing (Algorithm 1, §3.1), with integer parameters that a word RAM can compute exactly. They replace the real-valued quantities $n^\delta\log^2 n$, $3n^{1-\delta}$, $n^{2-\delta}\log^3 n$ and $2n^2\log^2 n$.
--
--   Let $A,B$ be finite sets of integers.
--
--   1. **Heavy values.** For an integer threshold $\tau$, a value $c$ is *$\tau$-heavy* if $0<\mathrm{count}(c)$ and $\tau\le \mathrm{count}(c)$, where $\mathrm{count}(c)=|\{(a,b)\in A\times B:a+b=c\}|$. A sample $R$ *covers the heavy values* if every $\tau$-heavy value lies in the marked set $C^\star=R+B$.
--   2. **Sample law.** $R$ is uniform among the subsets of $A$ of size $s$.
--   3. **Prime law.** $p$ is uniform among the primes in $[R_p,2R_p)$.
--   4. **Attempt law.** An attempt is a uniform prime together with $K$ independent uniformly random balanced partitions of $A$ into $L$ labelled parts.
--   5. **Load check.** An attempt passes if for every partition $k$,
--   $$\sum_{i,r}\bigl(d^{(k)}_{i,r}\bigr)^2\le\theta,$$
--   where $d^{(k)}_{i,r}$ is the number of unmarked pairs of $A^{(k)}_i\times B$ in residue class $r$ modulo $p$.
--   6. **Accepted runs.** The law of an accepted run is uniform on the passing attempts, and $J$ accepted runs are independent.
--
--   These laws let the analysis of §4 be stated for any integer parameters satisfying the inequalities the proofs need. That is the form a machine implementation of Theorem 1.1 with rational $\epsilon$ can instantiate.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, §3.1 Algorithm 1 and §4 (pp. 6–13), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_59.hex_01.Def_RecoveryStorage3SUM_Adaptive_Construction
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol

set_option autoImplicit false

namespace RecoveryStorage3SUM.Param

open RecoveryStorage3SUM.Adaptive

/-- `c ∈ A + B` is heavy for the integer threshold `τ`: `0 < count(c)` and `τ ≤ count(c)`. -/
def IsHeavyP (A B : Finset ℤ) (τ : ℕ) (c : ℤ) : Prop :=
  0 < countIn A B c ∧ τ ≤ countIn A B c

/-- Every heavy value (threshold `τ`) is marked by `R`. -/
def HeavyCoveredP (A B R : Finset ℤ) (τ : ℕ) : Prop :=
  ∀ c, IsHeavyP A B τ c → c ∈ markedSet R B

/-- The law of `R`: all subsets of `A` of size `s`. -/
def sampleSpaceP (A : Finset ℤ) (s : ℕ) : Finset (Finset ℤ) := A.powersetCard s

/-- The primes in `[Rp, 2 Rp)`. -/
def primeSpaceP (Rp : ℕ) : Finset ℕ := (Finset.Ico Rp (2 * Rp)).filter Nat.Prime

open Classical in
/-- A fresh attempt: a uniform prime in `[Rp, 2Rp)` and `K` independent balanced partitions into
`L` parts. -/
noncomputable def attemptSpaceP (A : Finset ℤ) (Rp K L : ℕ) : Finset (ℕ × (Fin K → A → Fin L)) :=
  primeSpaceP Rp ×ˢ partitionsSpace A K L

/-- The load check with integer threshold `θ`: `∑_{i,r} (d_{i,r}^{(k)})² ≤ θ` for every `k`. -/
def LoadCheckP {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (θ : ℕ) (x : ℕ × (Fin K → A → Fin L)) :
    Prop :=
  ∀ k : Fin K, squaredLoad B R x.1 (x.2 k) ≤ θ

open Classical in
/-- The law of an accepted attempt. -/
noncomputable def passingAttemptsP (A B R : Finset ℤ) (Rp θ K L : ℕ) :
    Finset (ℕ × (Fin K → A → Fin L)) :=
  (attemptSpaceP A Rp K L).filter (LoadCheckP B R θ)

open Classical in
/-- The law of `J` accepted runs, independent given `R`. -/
noncomputable def acceptedRunsP (A B R : Finset ℤ) (Rp θ J K L : ℕ) :
    Finset (Fin J → ℕ × (Fin K → A → Fin L)) :=
  Fintype.piFinset fun _ => passingAttemptsP A B R Rp θ K L

end RecoveryStorage3SUM.Param


