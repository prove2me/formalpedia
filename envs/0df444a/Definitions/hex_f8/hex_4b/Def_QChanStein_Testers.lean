-- Prove2me | Definitions.hex_f8.hex_4b.Def_QChanStein_Testers
-- name    : QChanStein_Testers
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:38.532969+00:00
-- url     : https://prove2.me/theorems/f84b57b4-c045-5d96-b2da-7d7dc2db2bc9
-- title:
--   Choi operators on $A^nB^n$, parallel/adaptive/general testers (Defs 2.1-2.3), $\beta^S_\varepsilon$, $D^{\varepsilon,S}_H$ (2.7) and the strong-converse exponent $E^S_{sc}$ (6.4)
-- statement:
--   Systems are finite types $a$ (input $A$) and $b$ (output $B$); channels are linear maps $\mathcal C:L(A)\to L(B)$ (published `MatrixMap a b ℂ`, `IsCPTP`). All logarithms are natural.
--
--   * **Choi operators.** $J^{\mathcal C}_{AB}=\sum_{i,j}|i\rangle\langle j|\otimes\mathcal C(|i\rangle\langle j|)$ (2.1), with the $A$ factor first (`choiAB`; the published `choi` has the factors in the order $B,A$). Operators on $n$ slots act on $A^nB^n$, indexed by $(\mathrm{Fin}\,n\to a)\times(\mathrm{Fin}\,n\to b)$; `prodChoi C` $=J^{\mathcal C_1}\otimes\cdots\otimes J^{\mathcal C_n}$ and `choiPow C n` $=(J^{\mathcal C})^{\otimes n}$, so $N_n=(J^{\mathcal N})^{\otimes n}$, $M_n=(J^{\mathcal M})^{\otimes n}$. `ptraceB` is the partial trace over the output factor. `accProb C n T` $=\operatorname{Re}\operatorname{Tr}[T(J^{\mathcal C})^{\otimes n}]$; for a tester $(T_1,T_2)$ the acceptance pair is $a=$ `accProb N n T₁`, $b=$ `accProb M n T₁` (2.8), and the Type-I error is `accProb N n T₂` (2.3).
--   * **Parallel testers** (2.4): $T_1,T_2\ge0$ and $T_1+T_2=\sigma_{A^n}\otimes1_{B^n}$ with $\sigma\ge0$, $\operatorname{Tr}\sigma=1$.
--   * **Adaptive testers** (2.5): $T_1,T_2\ge0$ and there are $R^{(1)},\dots,R^{(n)}$, $R^{(k)}\in L(A_1B_1\cdots A_{k-1}B_{k-1}A_k)$, with $R^{(k)}\ge0$, $\operatorname{Tr}_{A_k}R^{(k)}=R^{(k-1)}\otimes1_{B_{k-1}}$ ($2\le k\le n$), $\operatorname{Tr}R^{(1)}=1$ and $T_1+T_2=R^{(n)}\otimes1_{B_n}$. In Lean `R k` is $R^{(k+1)}$ on $(\mathrm{Fin}(k+1)\to a)\times(\mathrm{Fin}\,k\to b)$ (input slot $i$ and output slot $i$ are chronological slot $i+1$); `ptraceLastA` traces the last input slot and `kronLastB` tensors with the identity on the next output slot. For $n=0$ the normalization is $T_1+T_2=1$, which is also what the parallel and general classes give for $n=0$.
--   * **General testers** (2.6): $T_1,T_2\ge0$ and $\operatorname{Tr}[(T_1+T_2)(J^{\mathcal C_1}\otimes\cdots\otimes J^{\mathcal C_n})]=1$ for every collection of CPTP maps $\mathcal C_1,\dots,\mathcal C_n:A\to B$.
--   * `testers S n` for $S\in\{\mathrm{par},\mathrm{ada},\mathrm{gen}\}$ (`TesterClass`).
--   * $\beta^S_\varepsilon(\mathcal N^{\otimes n},\mathcal M^{\otimes n})=\inf\{\operatorname{Tr}[T_1M_n]:(T_1,T_2)\in S_n,\ \operatorname{Tr}[T_2N_n]\le\varepsilon\}$ in $[0,\infty]$ (`beta`), and $D^{\varepsilon,S}_H(\mathcal N^{\otimes n}\|\mathcal M^{\otimes n})=-\log\beta^S_\varepsilon$ in $[-\infty,+\infty]$ with $-\log0=+\infty$ (`DH`, (2.7)).
--   * **Strong-converse exponent** (6.4): $E^S_{sc}(r)=\inf\limsup_n-\frac1n\log a_n$ over sequences of testers $(T_{1,n},T_{2,n})\in S$ (one for every $n$) with $\liminf_n-\frac1n\log b_n\ge r$, where $a_n,b_n$ is the acceptance pair of the $n$-th tester and $-\log0=+\infty$ (`Esc`, `negLogRate`).
--
--   **Formalization Note** The infimum defining $\beta$ is taken in $[0,\infty]$ (`ENNReal`); it is never over an empty set for $0\le\varepsilon<1$ (take $T_2=0$). Sequences in `Esc` are indexed by every $n\in\mathbb N$; the $n=0$ tester (normalizer $1$) does not affect $\liminf$/$\limsup$.
-- source:
--   arXiv:2609.30268v1, Section 2, (2.1)-(2.8), pp. 3-5; (6.4), p. 16

import Mathlib
import Definitions.hex_4d.hex_5f.Def_RegChannelRenyi_ChannelDiv

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

/-!
# Choi operators, the three tester classes, `β^S_ε`, `D^{ε,S}_H` and `E^S_sc`

Zhu–Wang, *Quantum Channel Stein Theorem beyond Definite Causal Order*, arXiv:2609.30268v1,
Section 2 (pp. 3-5, (2.1)-(2.8)) and Section 6.2 ((6.4), p. 16).

* Systems are finite index types `a` (input `A`) and `b` (output `B`); channels are the published
  `MatrixMap a b ℂ` with the published `RegChannelRenyi.IsCPTP`. All logarithms are natural.
* `choiAB C` is the paper's unnormalized Choi operator `J^C_{AB} = Σ_{ij} |i⟩⟨j| ⊗ C(|i⟩⟨j|)`
  (2.1), with the `A` factor first: it is the published `RegChannelRenyi.choi C`
  (indexed `b × a`) with its two factors swapped.
* `n`-slot operators live on `A^nB^n`, the index type `Idx a b n = (Fin n → a) × (Fin n → b)`
  (all `A` factors, then all `B` factors, as in the paper, p. 3). `prodChoi C` is
  `J^{C_1} ⊗ ⋯ ⊗ J^{C_n}` and `choiPow C n = (J^C)^{⊗n}`; `N_n = choiPow N n`.
* A tester is a pair `(T₁, T₂)` of matrices on `A^nB^n`; `T₁` accepts `N` (p. 3). The classes
  `par` (2.4), `ada` (2.5) and `gen` (2.6) are sets of such pairs (Definitions 2.1-2.3).
* `beta S ε n N M` is `β^S_ε(N^{⊗n}, M^{⊗n})` in `[0, ∞]` and `DH S ε n N M = −log β` in `EReal`
  with `−log 0 = +∞` (2.7).
* `Esc S r N M` is the strong-converse exponent (6.4).
-/

namespace QChanStein

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The index type of `A^nB^n`: `n` input slots followed by `n` output slots. -/
abbrev Idx (a b : Type) (n : ℕ) : Type := (Fin n → a) × (Fin n → b)

/-- The unnormalized Choi operator `J^C_{AB} = (id_A ⊗ C)(|Γ⟩⟨Γ|)` (2.1), `A` factor first:
`J^C_{(i,k),(j,l)} = C(|i⟩⟨j|)_{kl}`; this is the published `choi C` with factors swapped. -/
def choiAB (C : MatrixMap a b ℂ) : Matrix (a × b) (a × b) ℂ :=
  Matrix.of fun p q => choi C (p.2, p.1) (q.2, q.1)

/-- The product Choi operator `J^{C_1} ⊗ ⋯ ⊗ J^{C_n}` on `A^nB^n` (grouped order). -/
def prodChoi {n : ℕ} (C : Fin n → MatrixMap a b ℂ) : Matrix (Idx a b n) (Idx a b n) ℂ :=
  Matrix.of fun p q => ∏ i, choiAB (C i) (p.1 i, p.2 i) (q.1 i, q.2 i)

/-- The tensor power `(J^C)^{⊗n}` on `A^nB^n`; `N_n = choiPow N n`, `M_n = choiPow M n`. -/
def choiPow (C : MatrixMap a b ℂ) (n : ℕ) : Matrix (Idx a b n) (Idx a b n) ℂ :=
  prodChoi (fun _ : Fin n => C)

/-- Partial trace over the second (output) factor: `(Tr_B X)_{ij} = Σ_k X_{(i,k),(j,k)}`. -/
def ptraceB {α β : Type} [Fintype β] (X : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => ∑ k, X (i, k) (j, k)

/-- The probability `Tr[T (J^C)^{⊗n}]` (real part of the trace; the trace is real and
nonnegative for positive semidefinite `T`). With `T = T₁` this is the acceptance probability of
the null hypothesis when the inserted channel is `C`: `a = accProb N n T₁`, `b = accProb M n T₁`
(2.8); `accProb N n T₂` is the Type-I error (2.3). -/
def accProb (C : MatrixMap a b ℂ) (n : ℕ) (T : Matrix (Idx a b n) (Idx a b n) ℂ) : ℝ :=
  (T * choiPow C n).trace.re

/-- Parallel testers (2.4), Definition 2.1: `T₁, T₂ ≥ 0`, `T₁ + T₂ = σ_{A^n} ⊗ 1_{B^n}` with
`σ ≥ 0`, `Tr σ = 1`. -/
def parTesters (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (n : ℕ) :
    Set (Matrix (Idx a b n) (Idx a b n) ℂ × Matrix (Idx a b n) (Idx a b n) ℂ) :=
  {T | T.1.PosSemidef ∧ T.2.PosSemidef ∧
    ∃ σ : Matrix (Fin n → a) (Fin n → a) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
      T.1 + T.2 = σ ⊗ₖ (1 : Matrix (Fin n → b) (Fin n → b) ℂ)}

/-- The index type of the adaptive normalizer `R^{(k+1)} ∈ L(A_1B_1 ⋯ A_kB_kA_{k+1})`:
`k + 1` input slots and `k` output slots (slot `i` of each family is chronological slot `i + 1`). -/
abbrev AdaIdx (a b : Type) (k : ℕ) : Type := (Fin (k + 1) → a) × (Fin k → b)

/-- `Tr_{A_{k+2}} R`: partial trace of an operator on `A_1B_1 ⋯ A_{k+1}B_{k+1}A_{k+2}` over its
last input slot. -/
def ptraceLastA {k : ℕ} (R : Matrix (AdaIdx a b (k + 1)) (AdaIdx a b (k + 1)) ℂ) :
    Matrix (Idx a b (k + 1)) (Idx a b (k + 1)) ℂ :=
  Matrix.of fun p q => ∑ x : a,
    R (Fin.snoc (α := fun _ => a) p.1 x, p.2) (Fin.snoc (α := fun _ => a) q.1 x, q.2)

/-- `R ⊗ 1_{B_{k+1}}`: an operator on `A_1B_1 ⋯ B_kA_{k+1}` tensored with the identity on the
next output slot `B_{k+1}` (the last output slot of the result). -/
def kronLastB {k : ℕ} (R : Matrix (AdaIdx a b k) (AdaIdx a b k) ℂ) :
    Matrix (Idx a b (k + 1)) (Idx a b (k + 1)) ℂ :=
  Matrix.of fun p q =>
    R (p.1, Fin.init p.2) (q.1, Fin.init q.2) * (if p.2 (Fin.last k) = q.2 (Fin.last k) then 1 else 0)

/-- The adaptive (co-comb) normalization (2.5) of `W = T₁ + T₂` on `n = m + 1` slots: there are
`R^{(1)}, …, R^{(n)}` (here `R 0, …, R m`, `R k` being the paper's `R^{(k+1)}` on
`A_1B_1 ⋯ A_kB_kA_{k+1}`) with `R^{(k)} ≥ 0` (`1 ≤ k ≤ n`),
`Tr_{A_k} R^{(k)} = R^{(k−1)} ⊗ 1_{B_{k−1}}` (`2 ≤ k ≤ n`), `Tr R^{(1)} = 1`, and
`W = R^{(n)} ⊗ 1_{B_n}`. For `n = 0` (no slot) the normalization is `W = 1`, which is also
what the parallel and general classes give at `n = 0`. -/
def IsAdaNormalizer (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    (n : ℕ) → Matrix (Idx a b n) (Idx a b n) ℂ → Prop
  | 0 => fun W => W = 1
  | m + 1 => fun W => ∃ R : (k : ℕ) → Matrix (AdaIdx a b k) (AdaIdx a b k) ℂ,
      (∀ k ≤ m, (R k).PosSemidef) ∧
      (∀ k < m, ptraceLastA (R (k + 1)) = kronLastB (R k)) ∧
      (R 0).trace = 1 ∧
      W = kronLastB (R m)

/-- Adaptive testers (2.5), Definition 2.2: `T₁, T₂ ≥ 0` and `T₁ + T₂` is an adaptive
normalizer. -/
def adaTesters (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (n : ℕ) :
    Set (Matrix (Idx a b n) (Idx a b n) ℂ × Matrix (Idx a b n) (Idx a b n) ℂ) :=
  {T | T.1.PosSemidef ∧ T.2.PosSemidef ∧ IsAdaNormalizer a b n (T.1 + T.2)}

/-- General testers (2.6), Definition 2.3: `T₁, T₂ ≥ 0` and
`Tr[(T₁ + T₂)(J^{C_1} ⊗ ⋯ ⊗ J^{C_n})] = 1` for every collection of CPTP maps
`C_1, …, C_n : A → B` (normalization on products of local channels only). -/
def genTesters (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (n : ℕ) :
    Set (Matrix (Idx a b n) (Idx a b n) ℂ × Matrix (Idx a b n) (Idx a b n) ℂ) :=
  {T | T.1.PosSemidef ∧ T.2.PosSemidef ∧
    ∀ C : Fin n → MatrixMap a b ℂ, (∀ i, IsCPTP (C i)) → ((T.1 + T.2) * prodChoi C).trace = 1}

/-- The three strategy classes `S ∈ {par, ada, gen}`. -/
inductive TesterClass
  | par
  | ada
  | gen

/-- The `n`-slot testers of class `S`. -/
def testers (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    TesterClass → (n : ℕ) →
      Set (Matrix (Idx a b n) (Idx a b n) ℂ × Matrix (Idx a b n) (Idx a b n) ℂ)
  | .par => parTesters a b
  | .ada => adaTesters a b
  | .gen => genTesters a b

/-- `β^S_ε(N^{⊗n}, M^{⊗n}) = inf {Tr[T₁ M_n] : (T₁, T₂) ∈ S_n, Tr[T₂ N_n] ≤ ε}` (2.4)-(2.6),
valued in `[0, ∞]`. -/
def beta (S : TesterClass) (ε : ℝ) (n : ℕ) (N M : MatrixMap a b ℂ) : ENNReal :=
  ⨅ (T : Matrix (Idx a b n) (Idx a b n) ℂ × Matrix (Idx a b n) (Idx a b n) ℂ)
    (_ : T ∈ testers a b S n ∧ accProb N n T.2 ≤ ε), ENNReal.ofReal (accProb M n T.1)

/-- The hypothesis-testing channel relative entropy
`D^{ε,S}_H(N^{⊗n}‖M^{⊗n}) = −log β^S_ε(N^{⊗n}, M^{⊗n})` (2.7), with `−log 0 = +∞`. -/
def DH (S : TesterClass) (ε : ℝ) (n : ℕ) (N M : MatrixMap a b ℂ) : EReal :=
  -ENNReal.log (beta S ε n N M)

/-- The rate `−(1/n) log x` in `EReal`, with `−log 0 = +∞` (used in (6.4)). -/
def negLogRate (n : ℕ) (x : ℝ) : EReal :=
  -((((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal x))

/-- The strong-converse exponent (6.4): the infimum, over sequences of testers
`(T_{1,n}, T_{2,n}) ∈ S` (one `n`-slot tester for every `n`) with
`liminf_n −n⁻¹ log b_n ≥ r`, of `limsup_n −n⁻¹ log a_n`, where `a_n = Tr[T_{1,n} N_n]`,
`b_n = Tr[T_{1,n} M_n]` and `−log 0 = +∞`. -/
def Esc (S : TesterClass) (r : ℝ) (N M : MatrixMap a b ℂ) : EReal :=
  ⨅ (T : (n : ℕ) → Matrix (Idx a b n) (Idx a b n) ℂ × Matrix (Idx a b n) (Idx a b n) ℂ)
    (_ : (∀ n, T n ∈ testers a b S n) ∧
      (r : EReal) ≤ liminf (fun n => negLogRate n (accProb M n (T n).1)) atTop),
    limsup (fun n => negLogRate n (accProb N n (T n).1)) atTop

end QChanStein


