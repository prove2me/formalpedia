-- Prove2me | Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
-- name    : ReputationExit_ChainStore
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:44.857607+00:00
-- url     : https://prove2.me/theorems/6ab27c7a-9b9b-5677-b1a6-14c0c2c76ceb
-- title:
--   Chain-store game with exit (Tables 1-2) and threshold constants
-- statement:
--   The chain-store stage game of Section 4: one entrant choosing In or Out, the incumbent choosing Fight (action $1$) or Accommodate (action $0$, footnote 17), $C=\{0,1\}$, the payoffs of Table 1 (incumbent $0,2,2-\delta,2$; entrant $-1,1,0,0$), the survival probabilities of Table 2 ($\varepsilon$ after In, $1-\eta$ after (Out, Fight), $1-\eta/2$ after (Out, Accommodate)), and a trivial public signal; and the constants $K=(1-\eta)(2-\delta)/\eta$, $\varepsilon_s=K/(K+2)$, $\bar\varepsilon=1-2/K$ of Proposition 4.
-- source:
--   arXiv:2404.18884v8, Section 4, Tables 1-2 and Proposition 4, pp. 17-18

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false

/-!
# The chain-store game with exit (Section 4, pp. 17--18)

One entrant (short-run player) chooses `In` or `Out`; the incumbent (long-run player) chooses
`Fight` (action `1`) or `Accommodate` (action `0`, footnote 17).  Payoffs are Table 1 and survival
probabilities are Table 2.  The public signal is trivial (`Unit`).
-/

namespace ReputationExit.ChainStore

open MeasureTheory Set

/-- The entrant's action. -/
inductive EntrantAction | in_ | out
  deriving DecidableEq

instance : Fintype EntrantAction :=
  ⟨{.in_, .out}, by intro a; cases a <;> simp⟩

instance : MeasurableSpace EntrantAction := ⊤
instance : TopologicalSpace EntrantAction := ⊥
instance : DiscreteTopology EntrantAction := ⟨rfl⟩

/-- The incumbent's action. -/
inductive IncumbentAction | fight | accommodate
  deriving DecidableEq

/-- The incumbent action coded by a real action: `1 ↦ Fight`, otherwise `Accommodate`
(the paper's action `0`). -/
noncomputable def incumbentOf (c : ℝ) : IncumbentAction :=
  if c = 1 then .fight else .accommodate

/-- Table 1, incumbent payoff. -/
def incumbentPayoff (δ : ℝ) : EntrantAction → IncumbentAction → ℝ
  | .in_, .fight => 0
  | .in_, .accommodate => 2
  | .out, .fight => 2 - δ
  | .out, .accommodate => 2

/-- Table 1, entrant payoff. -/
def entrantPayoff : EntrantAction → IncumbentAction → ℝ
  | .in_, .fight => -1
  | .in_, .accommodate => 1
  | .out, _ => 0

/-- Table 2, survival probability. -/
noncomputable def survival (ε η : ℝ) : EntrantAction → IncumbentAction → ℝ
  | .in_, _ => ε
  | .out, .fight => 1 - η
  | .out, .accommodate => 1 - η / 2

/-- The chain-store stage game: one entrant, `C = {0, 1}`, Tables 1 and 2. -/
noncomputable def game (δ ε η : ℝ) : StageGame 1 (fun _ => EntrantAction) Unit where
  C := {0, 1}
  zero_mem := by simp
  u _ a c := entrantPayoff (a 0) (incumbentOf c)
  v a c := incumbentPayoff δ (a 0) (incumbentOf c)
  f a c := survival ε η (a 0) (incumbentOf c)
  ρ _ _ _ := 1

/-- `F`, the action `1`. -/
def fight (δ ε η : ℝ) : (game δ ε η).toEnv.C :=
  ⟨1, by simp [game, StageGame.toEnv]⟩

/-- `K = (1-η)(2-δ)/η`. -/
noncomputable def K (δ η : ℝ) : ℝ := (1 - η) * (2 - δ) / η
/-- `ε_s = K/(K+2)`. -/
noncomputable def epsilonS (δ η : ℝ) : ℝ := K δ η / (K δ η + 2)
/-- `\bar ε = 1 - 2/K`. -/
noncomputable def epsilonBar (δ η : ℝ) : ℝ := 1 - 2 / K δ η

end ReputationExit.ChainStore


