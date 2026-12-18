-- Prove2me | Definitions.hex_c2.hex_33.Def_BoundedRandDistortion_sampleProb
-- name    : BoundedRandDistortion_sampleProb
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:35.984457+00:00
-- url     : https://prove2.me/theorems/c23389bc-b8e2-54d0-b8de-9bfb8b6631fc
-- title:
--   $q$-Empirical Sampling and its success probability
-- statement:
--   Draw $c_1,\dots,c_q$ independently from $D$ and return $\mathrm{Unif}\{c_1,\dots,c_q\}$, which selects each candidate with probability (multiplicity)/$q$. The probability that the output has a property $P$ is $\sum_{c\in C^q}\prod_i D(c_i)\,\mathbf 1[P(\mathrm{Unif}\{c\})]$.
-- source:
--   arXiv:2602.08871v2, Section 3.1, PDF p. 15-16

import Definitions.hex_0f.hex_14.Def_BoundedRandDistortion_IsStableKLottery

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators

namespace BoundedRandDistortion

variable {C : Type*} [Fintype C]

/-- `Unif{c_1, …, c_q}` (Section 3.1, PDF p. 16): each candidate is selected with probability
equal to its multiplicity among the `q` samples divided by `q`. -/
def empiricalLottery {q : ℕ} (c : Fin q → C) : C → ℝ :=
  fun j => ((Finset.univ.filter fun i => c i = j).card : ℝ) / (q : ℝ)

/-- `q`-Empirical Sampling from `D`: the probability, over `q` independent draws
`c_1, …, c_q ∼ D` with replacement, that the returned distribution `Unif{c_1, …, c_q}` has
property `P` (a finite sum over `C^q` of `∏_i D(c_i)`). -/
def sampleProb (D : C → ℝ) (q : ℕ) (P : (C → ℝ) → Prop) : ℝ :=
  ∑ c : Fin q → C, if P (empiricalLottery c) then drawProb D c else 0

end BoundedRandDistortion


