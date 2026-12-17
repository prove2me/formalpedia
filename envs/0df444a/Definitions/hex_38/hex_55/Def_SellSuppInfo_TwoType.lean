-- Prove2me | Definitions.hex_38.hex_55.Def_SellSuppInfo_TwoType
-- name    : SellSuppInfo_TwoType
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:28:50.283485+00:00
-- url     : https://prove2.me/theorems/385535dc-bc61-5b66-afab-0f9e43f2c1db
-- title:
--   The two-type problem (P), the value set S, f of (14), f′(0+) and exclusion of the low type
-- statement:
--   Two types $\pi_L,\pi_H$; $V_i(\sigma)=V(\sigma\mid\pi_i)$ and $\bar V_i=\bar U-U(\pi_i)$ (p. 22).
--   - A **menu** is $(\sigma_H,t_H),(\sigma_L,t_L)$; it is **feasible** for (P) under (ICH) $V_H(\sigma_H)-t_H\ge V_H(\sigma_L)-t_L$, (ICL) $V_L(\sigma_L)-t_L\ge V_L(\sigma_H)-t_H$, (IRH) $V_H(\sigma_H)-t_H\ge0$, (IRL) $V_L(\sigma_L)-t_L\ge0$; its revenue is $\rho_Ht_H+(1-\rho_H)t_L$; it is **optimal** if feasible with revenue at least that of every feasible menu.
--   - $S=\{(V_L(\sigma),V_H(\sigma)):\sigma\in\Pi\}$ (Lemma 3).
--   - $f(z)=\min\{V_H(\sigma):V_L(\sigma)=z,\ V_H(\sigma)\ge V_L(\sigma)\}$ (eq. (14)), as an infimum.
--   - $f'(0+)$ is represented by $\inf_{0<z\le\bar V_L}(f(z)-f(0))/z$; Theorem 2(ii) states it is the right limit.
--   - The objective of (15) is $z-\rho_Hf(z)$.
--   - **Excluding the low type is optimal**: some optimal menu has $V_L(\sigma_L)=0$.
--
--   **Formalization Note** $f$ is an `sInf`, which is the true infimum on $[0,\bar V_L]$ (nonempty by Lemma 3, bounded below by $z$); $f'(0+)$ is never Mathlib's `derivWithin`.
-- source:
--   Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Section 5, pp. 22–24, problem (P), eqs. (14)–(15)

import Mathlib
import Definitions.hex_58.hex_83.Def_SellSuppInfo_Model

namespace SellSuppInfo

/-!
# The two-type problem (P), the value set `S`, the function `f` of (14) and `f′(0+)`

Skënderaj, *Selling Supplemental Information*, arXiv:2511.14103v3, Section 5 (pp. 22–24):
problem (P) (p. 22), Lemma 3's set `S` (p. 23), eq. (14) (p. 24), eq. (15) and `f′(0+)` (p. 24).

**Formalization Note.**
* The type space is `{πL, πH}`; the theorems assume the paper's `U(πH) < U(πL) < Ū` and
  `ρH ∈ (0,1)`. `V_i(σ) = V(σ | π_i)`.
* `V̄_i = Ū − U(π_i)` (printed with an overbar): type `i`'s value of a signal that makes her act
  optimally (p. 22, "Let `σ*_H` be such that `V_H(σ*_H) = V̄_H`").
* A menu is `(σH, tH), (σL, tL)`; `IsFeasible2` is (ICH), (ICL), (IRH), (IRL) of (P);
  `revenue ρH m = ρH tH + (1 − ρH) tL`; an optimal menu is a feasible menu whose revenue is at
  least that of every feasible menu. Existence is not part of the definition.
* `fTwo z = min {V_H(σ) | σ ∈ Π, V_L(σ) = z, V_H(σ) ≥ V_L(σ)}` (14) is an `sInf`. For
  `z ∈ [0, V̄_L]` the constraint set is nonempty (Lemma 3 with `(0,0), (V̄_L, V̄_H) ∈ S` and
  `V̄_H > V̄_L`) and bounded below by `z`, so it is the true infimum; Theorem 2(i) states that it
  is attained.
* `fRightDeriv0 = inf_{0 < z ≤ V̄_L} (f(z) − f(0)) / z`. Theorem 2(ii) states that this is the
  right limit `lim_{z→0+} (f(z) − f(0)) / z`, i.e. `f′(0+)`; it is never Mathlib's
  `derivWithin` (whose junk value is `0`).
* `objective15 ρH z = z − ρH f(z)`, the objective of (15).
* "Excluding the low type" (p. 24, proof p. 44) means `V_L(σL) = 0` (her signal has no value to
  her); `ExclusionOptimal` = some optimal menu excludes her.
-/

variable {Ω A : Type*} [Fintype Ω] [Fintype A]

/-- A two-type menu `(σH, tH), (σL, tL)` (p. 22). -/
structure Menu2 (Ω : Type*) [Fintype Ω] where
  σH : Signal Ω
  tH : ℝ
  σL : Signal Ω
  tL : ℝ

/-- The constraints (ICH), (ICL), (IRH), (IRL) of problem (P), p. 22. -/
def IsFeasible2 (D : DecisionProblem Ω A) (πL πH : Signal Ω) (m : Menu2 Ω) : Prop :=
  V D m.σH πH - m.tH ≥ V D m.σL πH - m.tL ∧
    V D m.σL πL - m.tL ≥ V D m.σH πL - m.tH ∧
    V D m.σH πH - m.tH ≥ 0 ∧
    V D m.σL πL - m.tL ≥ 0

/-- The objective of (P): `ρH tH + (1 − ρH) tL`. -/
def revenue (ρH : ℝ) (m : Menu2 Ω) : ℝ :=
  ρH * m.tH + (1 - ρH) * m.tL

/-- An optimal menu of (P): feasible, with revenue at least that of every feasible menu. -/
def IsOptimalMenu (D : DecisionProblem Ω A) (πL πH : Signal Ω) (ρH : ℝ) (m : Menu2 Ω) : Prop :=
  IsFeasible2 D πL πH m ∧ ∀ m' : Menu2 Ω, IsFeasible2 D πL πH m' → revenue ρH m' ≤ revenue ρH m

/-- `V̄_i = Ū − U(π_i)`, type `i`'s value of full information. -/
noncomputable def Vbar (D : DecisionProblem Ω A) (π : Signal Ω) : ℝ :=
  Ubar D - U D π

/-- `S = {(V_L(σ), V_H(σ)) | σ ∈ Π}` (Lemma 3, p. 23). -/
def valueSet (D : DecisionProblem Ω A) (πL πH : Signal Ω) : Set (ℝ × ℝ) :=
  {p | ∃ σ : Signal Ω, p = (V D σ πL, V D σ πH)}

/-- The values `V_H(σ)` of the signals feasible in (14) at `z`: `V_L(σ) = z` and (IRH)
`V_H(σ) ≥ V_L(σ)`. -/
def fFeasibleValues (D : DecisionProblem Ω A) (πL πH : Signal Ω) (z : ℝ) : Set ℝ :=
  {y | ∃ σ : Signal Ω, V D σ πL = z ∧ V D σ πL ≤ V D σ πH ∧ V D σ πH = y}

/-- `f(z) = min_{σ∈Π} V_H(σ)` subject to `V_L(σ) = z` and (IRH), eq. (14), p. 24. -/
noncomputable def fTwo (D : DecisionProblem Ω A) (πL πH : Signal Ω) (z : ℝ) : ℝ :=
  sInf (fFeasibleValues D πL πH z)

/-- `inf_{0 < z ≤ V̄_L} (f(z) − f(0)) / z`; Theorem 2(ii) states it is the right derivative
`f′(0+)`. -/
noncomputable def fRightDeriv0 (D : DecisionProblem Ω A) (πL πH : Signal Ω) : ℝ :=
  sInf ((fun z => (fTwo D πL πH z - fTwo D πL πH 0) / z) '' Set.Ioc 0 (Vbar D πL))

/-- The objective `z − ρH f(z)` of (15), p. 24. -/
noncomputable def objective15 (D : DecisionProblem Ω A) (πL πH : Signal Ω) (ρH z : ℝ) : ℝ :=
  z - ρH * fTwo D πL πH z

/-- "Excluding the low type is optimal" (Theorem 2(ii), p. 24): some optimal menu gives the low
type a signal of no value to her, `V_L(σL) = 0`. -/
def ExclusionOptimal (D : DecisionProblem Ω A) (πL πH : Signal Ω) (ρH : ℝ) : Prop :=
  ∃ m : Menu2 Ω, IsOptimalMenu D πL πH ρH m ∧ V D m.σL πL = 0

end SellSuppInfo


