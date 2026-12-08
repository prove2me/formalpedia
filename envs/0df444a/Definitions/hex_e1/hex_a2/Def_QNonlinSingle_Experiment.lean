-- Prove2me | Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
-- name    : QNonlinSingle_Experiment
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:24.422012+00:00
-- url     : https://prove2.me/theorems/e1a29564-57b3-5d88-bca0-d5266e98f15e
-- title:
--   The randomized-measurement experiment: setting law, data law, expectation and variance
-- statement:
--   Let $\nu$ be a measure on $U(m)$ (the ensemble $\mathcal E$) and $P(V,x)$ an outcome distribution on a finite set $X$ for each unitary $V$ (Born's rule).
--
--   - `settingLaw ν P N_M`: the law of one setting, a unitary $V\sim\nu$ together with $N_M$ outcomes that are i.i.d. with law $P(V,\cdot)$ given $V$: the set $\{(V,b):V\in A\}$ has mass $\int_A\prod_iP(V,b_i)\,d\nu(V)$.
--   - `experimentLaw ν P N_U N_M`: the law of the data $\omega=((U_s)_{s\le N_U},(b_{s,i})_{s\le N_U,i\le N_M})$ with $U_1,\dots,U_{N_U}$ i.i.d. from $\nu$ and, given them, all outcomes independent with $b_{s,i}\sim P(U_s,\cdot)$ (fresh copies measured one at a time).
--   - `expect P f` $=\int f\,dP$ and `var P f` $=\int(f-\mathbb Ef)^2\,dP$ (used for bounded measurable estimators).
-- source:
--   arXiv:2605.09958v2, main text p. 2 (PDF 2); Algorithm 1, p. 6; SM p. 3 (PDF 13)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments

open MeasureTheory

noncomputable section

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-! The randomized-measurement experiment (arXiv:2605.09958v2, main text p. 2, Algorithm 1
p. 6, SM p. 3): `N_U` unitaries `U_s` drawn i.i.d. from an ensemble `ν`, and for each of them
`N_M` outcomes drawn i.i.d. (given `U_s`) from an outcome distribution `P(U_s, ·)` on a finite
set `X` (Born's rule; fresh copies of the state are measured one at a time). -/

/-- Law of one setting: a unitary `V ∼ ν` and its `N_M` outcomes, i.i.d. with law `P V`.
The mass of `{(V, b) : V ∈ A}` is `∫_A Π_i P(V, b_i) dν(V)`. -/
def settingLaw {m : ℕ} {X : Type*} [Fintype X] [MeasurableSpace X]
    (ν : Measure (U m)) (P : U m → X → ℝ) (NM : ℕ) : Measure (U m × (Fin NM → X)) :=
  ∑ b : Fin NM → X,
    (ν.withDensity (fun V => ENNReal.ofReal (∏ i, P V (b i)))).map (fun V => (V, b))

/-- Law of the whole experiment: data `ω = ((U_s)_s, (b_{s,i})_{s,i})` with `U_1, …, U_{N_U}`
i.i.d. from `ν` and, given them, all outcomes independent with `b_{s,i} ∼ P(U_s, ·)`. -/
def experimentLaw {m : ℕ} {X : Type*} [Fintype X] [MeasurableSpace X]
    (ν : Measure (U m)) [SigmaFinite ν] (P : U m → X → ℝ) (NU NM : ℕ) :
    Measure ((Fin NU → U m) × (Fin NU → Fin NM → X)) :=
  ∑ bs : Fin NU → Fin NM → X,
    ((Measure.pi fun _ : Fin NU => ν).withDensity
      (fun Vs => ENNReal.ofReal (∏ s, ∏ i, P (Vs s) (bs s i)))).map (fun Vs => (Vs, bs))

/-- Expectation `E[f]` under a law `P` (Bochner integral; used for bounded measurable `f`). -/
def expect {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) : ℝ := ∫ x, f x ∂P

/-- Variance `Var[f] = E[(f − E f)²]` under `P`. -/
def var {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ x, (f x - expect P f) ^ 2 ∂P

end QNonlinSingle


