-- Prove2me | Definitions.hex_d5.hex_ca.Def_CityToy
-- name    : CityToy
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-05T14:44:18.464722+00:00
-- url     : https://prove2.me/theorems/d5caedc6-93cf-55cb-89fc-fa648c656990
-- title:
--   Permuted puzzles toy conjecture: samples, rank test, circuits
-- statement:
--   Shared model for the Boyle–Ishai–Pass–Wootters *Toy Conjecture* on permuted polynomial graphs and its refutation. All probabilities are over uniform coins from finite types: $\Pr_\Omega[E]=|\{\omega\in\Omega:E(\omega)\}|/|\Omega|$.
--
--   **Samples.** Let $F$ be a finite field with $q=|F|$ elements. For a permutation $\pi$ of $F\times F$ and $f:F\to F$, the *permuted graph* is
--   $$\mathrm{permGraph}_\pi(f)=\{\pi(x,f(x)) : x\in F\}\subseteq F\times F.$$
--   $\mathrm{polySamples}_{d,m}(\pi,c)$ is the list of $m$ permuted graphs of the polynomials $p_i(x)=\sum_{j\le d}c_{i,j}x^j$ (one common $\pi$); $\mathrm{funSamples}_m(\pi,f)$ is the list of permuted graphs of arbitrary functions $f_1,\dots,f_m$. Sampling $\pi$ and $c$ (resp. $f$) uniformly gives the polynomial and random worlds.
--
--   **Rank test.** $\mathrm{incidence}(S)$ is the $m\times(F\times F)$ matrix over $F$ with entry $1$ at $(i,u)$ iff $u\in S_i$. $\mathrm{rankTest}(S)$ accepts iff its rank is below $q^2-q+1$.
--
--   **Circuits.** A circuit over $F$ with inputs indexed by $\iota$ is a straight-line program of gates: input $x_i$, constant $c\in F$, $a+b$, $a-b$, $a\cdot b$, and the zero test $[w_a=0]$, each referring to earlier wires. Its size is the number of gates; it accepts iff its last wire is nonzero. A circuit reads samples through their flattened incidence matrix $\mathrm{encode}(S)$.
--
--   **The conjecture.** A field family assigns to each $\lambda$ a finite field $F_\lambda$. With $m=\lambda^{100}$ samples and degree $\le\lambda$, the advantage of a circuit $C_\lambda$ is
--   $$\mathrm{adv}(\lambda,C_\lambda)=\Bigl|\Pr_{\pi,c}[C_\lambda(\mathrm{encode}(\mathrm{polySamples}))=1]-\Pr_{\pi,f}[C_\lambda(\mathrm{encode}(\mathrm{funSamples}))=1]\Bigr|.$$
--   A circuit family is *polynomial-size* if $|C_\lambda|\le\lambda^k+k$ for some $k$, and $\varepsilon$ is *negligible* if for every $c$, $\varepsilon(\lambda)\le\lambda^{-c}$ for all large $\lambda$. $\mathrm{ToyConj}(F_\bullet)$ states that every polynomial-size circuit family has negligible advantage.
--
--   $\mathrm{NewToyConj}$ is the Blackwell–Wootters replacement conjecture, in which each sample reveals the permuted graph only on an independent uniform set of $100\lambda$ points. It is included for reference; no theorem concerns it.
--
--   **Formalization Note** Circuit families are arbitrary Lean functions of $\lambda$, so $\mathrm{ToyConj}$ is the non-uniform version of the conjecture. The zero test is one primitive gate; over a finite field it equals $1-x^{q-1}$, i.e. $O(\log q)$ multiplications. $\mathrm{NewToyConj}$ is vacuous unless $|F_\lambda|\ge100\lambda$.
-- source:
--   K. Blackwell, M. Wootters, A Note on the Permuted Puzzles Toy Conjecture, https://arxiv.org/abs/2108.07885 (rank attack); E. Boyle, J. Holmgren, F. Ma, M. Weiss, On the Security of Doubly Efficient PIR, https://eprint.iacr.org/2021/1113 (independent attack); E. Boyle, Y. Ishai, R. Pass, M. Wootters, Can We Access a Database Both Locally and Privately?, TCC 2017, https://eprint.iacr.org/2017/567 (Toy Conjecture 4.6)

import Mathlib

/-!
# The permuted puzzles toy conjecture and its refutation

Boyle–Ishai–Pass–Wootters (TCC 2017, Toy Conjecture 4.6): over a finite field `F` with
`|F| = q ≈ λ²`, for a secret uniform permutation `π` of `F × F` and `m = λ¹⁰⁰` samples, the
permuted graphs `Sᵢ = {π(x, pᵢ(x)) : x ∈ F}` of uniform polynomials `pᵢ` of degree `≤ λ` are
computationally indistinguishable from the permuted graphs of uniform functions `F → F`.

Blackwell–Wootters (arXiv 2108.07885) and Boyle–Holmgren–Ma–Weiss (eprint 2021/1113) refute it
with a rank test on the `m × q²` incidence matrix of the samples.

Efficiency is modelled by non-uniform arithmetic circuits over `F` (straight-line programs
with input, constant, `+`, `-`, `*` and zero-test gates), whose size is the number of gates.
The zero-test gate is one primitive gate here; it equals `1 - x ^ (q - 1)`, which costs
`O(log q)` multiplication gates. Circuit families are non-uniform, so refuting `ToyConj`
refutes the conjecture against non-uniform polynomial-size adversaries.
All randomness is uniform over finite types.
-/

namespace CityToy

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

section Samples

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- The polynomial `x ↦ ∑ⱼ cⱼ xʲ` of degree at most `d`, given by its coefficients. -/
def evalCoeffs {d : ℕ} (c : Fin (d + 1) → F) (x : F) : F :=
  ∑ j : Fin (d + 1), c j * x ^ (j : ℕ)

/-- The permuted graph `{π(x, f x) : x ∈ F}` of `f : F → F`. -/
def permGraph (π : Equiv.Perm (F × F)) (f : F → F) : Finset (F × F) :=
  Finset.univ.image fun x => π (x, f x)

/-- Toy-conjecture samples from polynomials: a permutation `π` and coefficient vectors of `m`
polynomials of degree `≤ d` give the `m` permuted graphs. -/
def polySamples (d m : ℕ) (w : Equiv.Perm (F × F) × (Fin m → Fin (d + 1) → F)) :
    Fin m → Finset (F × F) :=
  fun i => permGraph F w.1 (evalCoeffs F (w.2 i))

/-- Toy-conjecture samples from functions: a permutation `π` and `m` functions `F → F` give
the `m` permuted graphs. -/
def funSamples (m : ℕ) (w : Equiv.Perm (F × F) × (Fin m → F → F)) :
    Fin m → Finset (F × F) :=
  fun i => permGraph F w.1 (w.2 i)

/-- The `m × (F × F)` incidence matrix of `m` subsets of `F × F` over `F`. -/
def incidence {m : ℕ} (U : Fin m → Finset (F × F)) : Matrix (Fin m) (F × F) F :=
  fun i c => if c ∈ U i then 1 else 0

/-- The rank test of Blackwell–Wootters: accept ("polynomials") iff the incidence matrix has
rank below `q² - q + 1`, where `q = |F|`. -/
noncomputable def rankTest {m : ℕ} (U : Fin m → Finset (F × F)) : Bool := by
  classical
  exact decide ((incidence F U).rank < Fintype.card F ^ 2 - Fintype.card F + 1)

end Samples

/-! ## Arithmetic circuits over a field -/

/-- A gate of an arithmetic circuit over `F` with inputs indexed by `ι`. Arguments refer to
earlier wires by position (`0` is the first gate); a reference to a wire that is not yet
defined reads `0`. `isZero a` outputs `1` if wire `a` is `0` and `0` otherwise. -/
inductive Gate (F : Type) (ι : Type)
  | input (i : ι)
  | const (c : F)
  | add (a b : ℕ)
  | sub (a b : ℕ)
  | mul (a b : ℕ)
  | isZero (a : ℕ)

/-- An arithmetic circuit (straight-line program): a list of gates. Its size is the number of
gates, its output is the value of its last gate, and it accepts iff the output is nonzero. -/
structure Circuit (F : Type) (ι : Type) where
  gates : List (Gate F ι)

variable {F : Type} [Field F] [DecidableEq F] {ι : Type}

/-- Value of a gate on input `x`, given the values `vals` of the earlier wires. -/
def Gate.eval (x : ι → F) (vals : List F) : Gate F ι → F
  | .input i => x i
  | .const c => c
  | .add a b => vals.getD a 0 + vals.getD b 0
  | .sub a b => vals.getD a 0 - vals.getD b 0
  | .mul a b => vals.getD a 0 * vals.getD b 0
  | .isZero a => if vals.getD a 0 = 0 then 1 else 0

/-- Number of gates. -/
def Circuit.size (C : Circuit F ι) : ℕ := C.gates.length

/-- Values of all wires on input `x`, in order. -/
def Circuit.values (C : Circuit F ι) (x : ι → F) : List F :=
  C.gates.foldl (fun vals g => vals ++ [g.eval x vals]) []

/-- Output of the circuit on input `x`: the value of the last gate (`0` if there is none). -/
def Circuit.output (C : Circuit F ι) (x : ι → F) : F := (C.values x).getLastD 0

/-- The circuit accepts `x` iff its output is nonzero. -/
def Circuit.accepts (C : Circuit F ι) (x : ι → F) : Bool := decide (C.output x ≠ 0)

/-- The input to a distinguisher for `m` samples: the entries of their incidence matrix. -/
def encode {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (U : Fin m → Finset (F × F)) : Fin m × (F × F) → F :=
  fun p => incidence F U p.1 p.2

/-! ## The toy conjecture -/

/-- A family of finite fields `F λ`, one for each security parameter `λ`. -/
structure FieldFamily where
  F : ℕ → Type
  [field : ∀ l, Field (F l)]
  [fintype : ∀ l, Fintype (F l)]
  [deq : ∀ l, DecidableEq (F l)]

attribute [instance] FieldFamily.field FieldFamily.fintype FieldFamily.deq

/-- The number of samples `m = λ¹⁰⁰` in the toy conjecture. -/
def toyM (l : ℕ) : ℕ := l ^ 100

/-- A distinguisher family for the toy conjecture: at security parameter `λ`, a circuit over
`F λ` reading the `λ¹⁰⁰ × (F λ × F λ)` incidence matrix of the samples. -/
abbrev ToyDist (FF : FieldFamily) : Type :=
  (l : ℕ) → Circuit (FF.F l) (Fin (toyM l) × (FF.F l × FF.F l))

/-- Advantage of a circuit at security parameter `λ`: the difference between its acceptance
probabilities on samples from uniform polynomials of degree `≤ λ` and from uniform
functions, with a common uniform permutation `π`. -/
noncomputable def advToy (FF : FieldFamily) (l : ℕ)
    (C : Circuit (FF.F l) (Fin (toyM l) × (FF.F l × FF.F l))) : ℝ :=
  |prob (fun w : Equiv.Perm (FF.F l × FF.F l) × (Fin (toyM l) → Fin (l + 1) → FF.F l) =>
      C.accepts (encode (polySamples (FF.F l) l (toyM l) w)) = true) -
    prob (fun w : Equiv.Perm (FF.F l × FF.F l) × (Fin (toyM l) → FF.F l → FF.F l) =>
      C.accepts (encode (funSamples (FF.F l) (toyM l) w)) = true)|

/-- A function `ε : ℕ → ℝ` is negligible if it is eventually below `1/λᶜ` for every `c`. -/
def Negligible (ε : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ l ≥ N, ε l ≤ 1 / (l : ℝ) ^ c

/-- A circuit family has polynomial size if its size at `λ` is at most `λᵏ + k` for some `k`. -/
def PolySize (FF : FieldFamily) (C : ToyDist FF) : Prop :=
  ∃ k : ℕ, ∀ l, (C l).size ≤ l ^ k + k

/-- **Toy Conjecture 4.6 of BIPW17** for the field family `FF`: every polynomial-size
non-uniform arithmetic circuit family has negligible advantage. (BIPW17 state it for
polynomial-time adversaries; this is the non-uniform version.) -/
def ToyConj (FF : FieldFamily) : Prop :=
  ∀ C : ToyDist FF, PolySize FF C → Negligible fun l => advToy FF l (C l)

/-- **New Toy Conjecture of Blackwell–Wootters** (stated for reference; open): as the toy
conjecture, but sample `i` reveals only the points `π(x, fᵢ(x))` for `x` in an independent
uniform subset `Ωᵢ ⊆ F` of size `100 λ`. It is meaningful only for families with
`|F λ| ≥ 100 λ` eventually (e.g. `|F λ| = Θ(λ²)`); otherwise both probabilities are `0`. -/
def NewToyConj (FF : FieldFamily) : Prop :=
  ∀ C : (l : ℕ) → Circuit (FF.F l) (Fin (toyM l) × (FF.F l × FF.F l)),
    (∃ k : ℕ, ∀ l, (C l).size ≤ l ^ k + k) →
    Negligible fun l =>
      |prob (fun w : (Equiv.Perm (FF.F l × FF.F l) × (Fin (toyM l) → Fin (l + 1) → FF.F l)) ×
            (Fin (toyM l) → {S : Finset (FF.F l) // S.card = 100 * l}) =>
          (C l).accepts (encode fun i =>
            ((w.2 i).1.image fun x => w.1.1 (x, evalCoeffs (FF.F l) (w.1.2 i) x))) = true) -
        prob (fun w : (Equiv.Perm (FF.F l × FF.F l) × (Fin (toyM l) → FF.F l → FF.F l)) ×
            (Fin (toyM l) → {S : Finset (FF.F l) // S.card = 100 * l}) =>
          (C l).accepts (encode fun i =>
            ((w.2 i).1.image fun x => w.1.1 (x, w.1.2 i x))) = true)|

end CityToy


