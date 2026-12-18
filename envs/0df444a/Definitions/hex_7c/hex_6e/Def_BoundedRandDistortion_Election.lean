-- Prove2me | Definitions.hex_7c.hex_6e.Def_BoundedRandDistortion_Election
-- name    : BoundedRandDistortion_Election
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:45.914747+00:00
-- url     : https://prove2.me/theorems/7c6e1b85-320e-59f0-b2af-745a9fcfa1d0
-- title:
--   Elections, lotteries and the fractions $s_{i\succ j}$, $s_{I\succ j}$, $s_{j\succ I}$, $s_{D\succ D'}$
-- statement:
--   An election consists of a finite voter set $V$ and a finite candidate set $C$, each voter $v$ having a strict total order $\succ_v$ on $C$. For a voter predicate $\mathcal P$, $s_{\mathcal P}=|S_{\mathcal P}|/n$. $s_{i\succ j}$ is the fraction of voters preferring $i$ to $j$ for $i\ne j$, and $s_{j\succ j}=1/2$ by stipulation. $s_{I\succ j}$ ($s_{j\succ I}$) is the fraction of voters preferring every member of $I$ to $j$ ($j$ to every member of $I$); it is $0$ when $j\in I$. A lottery is a probability vector on $C$; $P(I)$ is its mass on $I$ and $D(I)$ the conditional lottery. Lottery fractions are averages: $s_{i\succ D}=\sum_j D(j)s_{i\succ j}$, $s_{D\succ j}=\sum_i D(i)s_{i\succ j}$, $s_{D\succ D'}=\sum_{i,j}D(i)D'(j)s_{i\succ j}$, with the stipulation $s_{j\succ j}=1/2$ inside the averages (so $s_{D\succ D}=1/2$), as the paper uses it.
-- source:
--   arXiv:2602.08871v2, Section 2.1, PDF p. 7-8

import Mathlib

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- An election `(V, C, ≻_V)` (arXiv:2602.08871v2, Section 2.1, PDF p. 7): every voter `v`
has a strict total order `prefers v` on the candidates; `prefers v i j` reads `i ≻_v j`.
Finiteness of `V` and `C` is supplied by `Fintype` instances where needed, and the standing
assumption `n ≥ 1` by a `Nonempty V` hypothesis on each statement. -/
structure Election (V C : Type*) where
  prefers : V → C → C → Prop
  strictTotal : ∀ v, IsStrictTotalOrder C (prefers v)

variable {V C : Type*} [Fintype V] [Fintype C]

/-- `s_𝒫 = |S_𝒫| / n`, the fraction of voters satisfying the predicate `P`. -/
def voterFrac (V : Type*) [Fintype V] (P : V → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card V : ℝ)

/-- `s_{i≻j}`: the fraction of voters preferring `i` to `j`, with the paper's stipulation
`s_{j≻j} = 1/2`. -/
def sPair (E : Election V C) (i j : C) : ℝ :=
  if i = j then 1 / 2 else voterFrac V (fun v => E.prefers v i j)

/-- `s_{I≻j}`: the fraction of voters preferring every candidate of `I` to `j`
(it is `0` when `j ∈ I`, because no voter prefers `j` to itself). -/
def sSetCand (E : Election V C) (I : Finset C) (j : C) : ℝ :=
  voterFrac V (fun v => ∀ i ∈ I, E.prefers v i j)

/-- `s_{j≻I}`: the fraction of voters preferring `j` to every candidate of `I`. -/
def sCandSet (E : Election V C) (j : C) (I : Finset C) : ℝ :=
  voterFrac V (fun v => ∀ i ∈ I, E.prefers v j i)

/-- A lottery (probability distribution) over the candidates. -/
def IsLottery (D : C → ℝ) : Prop :=
  (∀ c, 0 ≤ D c) ∧ ∑ c, D c = 1

/-- `P(I)`, the probability mass that `D` puts on the candidate set `I`. -/
def mass (D : C → ℝ) (I : Finset C) : ℝ :=
  ∑ c ∈ I, D c

/-- `D(I)`, the lottery `D` conditioned on the selected candidate lying in `I`
(meaningful when `P(I) > 0`). -/
def condLottery (D : C → ℝ) (I : Finset C) : C → ℝ :=
  fun c => if c ∈ I then D c / mass D I else 0

/-- `s_{i≻D} = E_{j∼D}[s_{i≻j}]` (tie convention `s_{i≻i} = 1/2` inside the average). -/
def sCandLot (E : Election V C) (i : C) (D : C → ℝ) : ℝ :=
  ∑ j, D j * sPair E i j

/-- `s_{D≻j} = E_{i∼D}[s_{i≻j}]`. -/
def sLotCand (E : Election V C) (D : C → ℝ) (j : C) : ℝ :=
  ∑ i, D i * sPair E i j

/-- `s_{D≻D'} = E_{i∼D, j∼D'}[s_{i≻j}]`, so that `s_{D≻D} = 1/2`. -/
def sLot (E : Election V C) (D D' : C → ℝ) : ℝ :=
  ∑ i, ∑ j, D i * D' j * sPair E i j

end BoundedRandDistortion


