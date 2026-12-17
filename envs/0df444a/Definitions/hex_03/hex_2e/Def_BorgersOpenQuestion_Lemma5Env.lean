-- Prove2me | Definitions.hex_03.hex_2e.Def_BorgersOpenQuestion_Lemma5Env
-- name    : BorgersOpenQuestion_Lemma5Env
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:58:29.475751+00:00
-- url     : https://prove2.me/theorems/032e7643-43d2-50b0-9bcc-88cfe890f05f
-- title:
--   The two-agent three-outcome environment and the mechanism M̂ of Lemma 5
-- statement:
--   Section 5.2 (p. 15). Agents $I=\{i_1,i_2\}$ (`Fin 2`, $i_1=0$, $i_2=1$), outcomes $Z=\{a,b,c\}$ (`Outcome3`).
--
--   1. $\hat\theta$: $i_1$ ranks $b\succ a\succ c$, $i_2$ ranks $c\succ a\succ b$.
--   2. $\hat\Theta=(\Theta^{\mathrm{una}}\cap\Theta^{\mathrm{strict}})\cup\{\hat\theta\}$, $\hat\Omega=\bigcup_{\theta\in\hat\Theta}\Omega^{[\theta,\mathbb R]}$.
--   3. $\hat M=\langle\hat S,\hat g\rangle$ with $\hat S_{i_1}=\hat S_{i_2}=Z$ and $\hat g$ given by the table (row $\hat s_{i_1}$, column $\hat s_{i_2}$):
--
--   | $\hat g$ | $a$ | $b$ | $c$ |
--   |---|---|---|---|
--   | $a$ | $a$ | $\tfrac14a+\tfrac34b$ | $\tfrac12a+\tfrac12b$ |
--   | $b$ | $\tfrac12a+\tfrac12c$ | $b$ | $\tfrac12b+\tfrac12c$ |
--   | $c$ | $\tfrac14a+\tfrac34c$ | $\tfrac12b+\tfrac12c$ | $c$ |
--
--   The SCF $\hat f$ is characterized in Lemma 5 by its defining properties.
-- source:
--   Xiong, Börgers’s Open Question Resolved, arXiv:2509.20790v1, Section 5.2, p. 15

import Mathlib
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model

namespace BorgersOpenQuestion

/-!
# The two-agent, three-outcome environment of Lemma 5 and the mechanism `M̂`

Xiong, *Börgers’s Open Question Resolved*, arXiv:2509.20790v1, Section 5.2, p. 15.

**Formalization Note.**
* Agents are `Fin 2`, with `i1 = 0` and `i2 = 1`; outcomes are the type `Outcome3` with the three
  elements `a`, `b`, `c`.
* `thetaHat` is the state `θ̂`: agent `i1` ranks `b ≻ a ≻ c`, agent `i2` ranks `c ≻ a ≻ b`. It is
  given by rank functions (`0` = best): `z ⪰ z'` iff `rank z ≤ rank z'`.
* `ThetaHat = (Θuna ∩ Θstrict) ∪ {θ̂}` and `OmegaHat = ∪_{θ∈Θ̂} Ω[θ, ℝ]` (the ordinal problem).
  The SCF `f̂` is not a definition here: Lemma 5 quantifies over every `f` with `f(θ̂) = a` and
  `f(θ)` the common top outcome on `Θuna ∩ Θstrict`, which determines `f` on `Θ̂` (p. 15).
* `M̂ = ⟨Ŝ, ĝ⟩`: `Ŝ_{i1} = Ŝ_{i2} = Z`, and `ghat s` is the lottery in row `s i1`, column `s i2`
  of the table on p. 15, transcribed from the rendered page:

  | `ĝ` | `a` | `b` | `c` |
  |---|---|---|---|
  | `a` | `a` | `¼a + ¾b` | `½a + ½b` |
  | `b` | `½a + ½c` | `b` | `½b + ½c` |
  | `c` | `¼a + ¾c` | `½b + ½c` | `c` |

  `cellHat r c` lists the probabilities of `(a, b, c)` in that cell.
-/

/-- The three social outcomes `Z = {a, b, c}` of Section 5.2 (p. 15). -/
inductive Outcome3
  | a
  | b
  | c
  deriving DecidableEq, Repr

instance : Fintype Outcome3 :=
  ⟨{Outcome3.a, Outcome3.b, Outcome3.c}, by intro x; cases x <;> simp⟩

/-- Rank (`0` = best) of each outcome for the two agents at `θ̂`:
`i1 = 0` ranks `b ≻ a ≻ c`, `i2 = 1` ranks `c ≻ a ≻ b`. -/
def rankHat : Fin 2 → Outcome3 → ℕ
  | 0, Outcome3.b => 0
  | 0, Outcome3.a => 1
  | 0, Outcome3.c => 2
  | 1, Outcome3.c => 0
  | 1, Outcome3.a => 1
  | 1, Outcome3.b => 2

/-- The state `θ̂` (p. 15): `z ⪰θ̂_i z'` iff `z` is ranked at least as high as `z'` by agent `i`. -/
def thetaHat : Fin 2 → Outcome3 → Outcome3 → Prop :=
  fun i z z' => rankHat i z ≤ rankHat i z'

/-- `Θ̂ = (Θuna ∩ Θstrict) ∪ {θ̂}` (p. 15). -/
def ThetaHat : Set (Fin 2 → Outcome3 → Outcome3 → Prop) :=
  (unaDomain (Fin 2) Outcome3 ∩ strictDomain (Fin 2) Outcome3) ∪ {thetaHat}

/-- `Ω̂ = ∪_{θ∈Θ̂} Ω[θ, ℝ]` (p. 15). -/
def OmegaHat : Set (Fin 2 → Outcome3 → ℝ) :=
  repUnion ThetaHat

/-- The probabilities `(P(a), P(b), P(c))` in row `s_{i1}`, column `s_{i2}` of the table of `ĝ`
(p. 15). -/
noncomputable def cellHat : Outcome3 → Outcome3 → ℝ × ℝ × ℝ
  | Outcome3.a, Outcome3.a => (1, 0, 0)
  | Outcome3.a, Outcome3.b => (1 / 4, 3 / 4, 0)
  | Outcome3.a, Outcome3.c => (1 / 2, 1 / 2, 0)
  | Outcome3.b, Outcome3.a => (1 / 2, 0, 1 / 2)
  | Outcome3.b, Outcome3.b => (0, 1, 0)
  | Outcome3.b, Outcome3.c => (0, 1 / 2, 1 / 2)
  | Outcome3.c, Outcome3.a => (1 / 4, 0, 3 / 4)
  | Outcome3.c, Outcome3.b => (0, 1 / 2, 1 / 2)
  | Outcome3.c, Outcome3.c => (0, 0, 1)

/-- The probability vector of a cell. -/
noncomputable def cellVec (p : ℝ × ℝ × ℝ) : Outcome3 → ℝ
  | Outcome3.a => p.1
  | Outcome3.b => p.2.1
  | Outcome3.c => p.2.2

lemma cellVec_mem (r col : Outcome3) : cellVec (cellHat r col) ∈ stdSimplex ℝ Outcome3 := by
  have hsum : ∀ v : Outcome3 → ℝ, ∑ z, v z = v Outcome3.a + v Outcome3.b + v Outcome3.c := by
    intro v
    have : (Finset.univ : Finset Outcome3) = {Outcome3.a, Outcome3.b, Outcome3.c} := rfl
    rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, add_assoc]
  refine ⟨?_, ?_⟩
  · intro z
    cases r <;> cases col <;> cases z <;> norm_num [cellHat, cellVec]
  · rw [hsum]
    cases r <;> cases col <;> norm_num [cellHat, cellVec]

/-- The outcome function `ĝ : Ŝ → Δ(Z)` of `M̂` (p. 15), with `Ŝ_{i1} = Ŝ_{i2} = Z`. -/
noncomputable def ghat (s : Fin 2 → Outcome3) : Lottery Outcome3 :=
  ⟨cellVec (cellHat (s 0) (s 1)), cellVec_mem (s 0) (s 1)⟩

end BorgersOpenQuestion


