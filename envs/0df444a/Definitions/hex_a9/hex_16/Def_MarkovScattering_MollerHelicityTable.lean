-- Prove2me | Definitions.hex_a9.hex_16.Def_MarkovScattering_MollerHelicityTable
-- name    : MarkovScattering_MollerHelicityTable
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:25:09.115383+00:00
-- url     : https://prove2.me/theorems/a91613c3-b43c-5646-9313-e67e9a87fb82
-- title:
--   Massive Møller helicity table and center-of-mass spin average
-- statement:
--   Defines the sixteen helicity entries from the five supplied massive amplitude formulas, the spin average, and the textbook center-of-mass expression at unit coupling. The table and quoted expression are inputs.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/MollerMassive.lean#L16-L181

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
namespace MarkovScattering.MollerObservables

/-- Return odds of the chain at rates `y₁`, `y₂`. -/
noncomputable def returnOdds (y₁ y₂ : ℝ) : ℝ := (y₁ + y₂) * (1 / y₁ + 1 / y₂)

/-- Word ratio of the chain at rates `y₁`, `y₂`. -/
noncomputable def wordRatio (y₁ y₂ : ℝ) : ℝ := y₁ / y₂
end MarkovScattering.MollerObservables
namespace MarkovScattering.MollerMassive
/-- The five kinds of helicity configuration `(h₁ h₂; h₃ h₄)`. -/
inductive Family
  | same | kept | swapped | double | oneFlip
  deriving DecidableEq

instance : Fintype Family :=
  ⟨{.same, .kept, .swapped, .double, .oneFlip}, fun h => by cases h <;> simp⟩

/-- A helicity configuration: `true` is `+`. -/
abbrev Config := Bool × Bool × Bool × Bool

/-- Kind of a configuration: all equal pairs `h₁ = h₂`, `h₃ = h₄` and `h₁ = h₃` give `same`,
`h₁ = h₂`, `h₃ = h₄`, `h₁ ≠ h₃` give `double`; `h₁ ≠ h₂`, `h₃ ≠ h₄` give `kept` if `h₁ = h₃`
and `swapped` otherwise; the remaining eight have an odd number of minus signs. -/
def family : Config → Family
  | (a, b, c, d) =>
    if a = b ∧ c = d then (if a = c then .same else .double)
    else if a ≠ b ∧ c ≠ d then (if a = c then .kept else .swapped)
    else .oneFlip

/-- The sign of a one-flip amplitude: `-1` for `(++;+-)`, `(++;-+)`, `(+-;--)`, `(-+;--)`,
`+1` for `(+-;++)`, `(-+;++)`, `(--;+-)`, `(--;-+)` (convention dependent). -/
def flipSign : Config → ℝ
  | (a, b, c, _) =>
    if a = b then (if a then -1 else 1) else (if c then 1 else -1)

/-- Closed form for equal helicities: `(2+κ) R - 2κ`. -/
noncomputable def ampSame (κ R : ℝ) : ℝ := (2 + κ) * R - 2 * κ
/-- Closed form for opposite helicities kept: `(2+κ)/r - κ`. -/
noncomputable def ampKept (κ r : ℝ) : ℝ := (2 + κ) / r - κ
/-- Closed form for opposite helicities swapped: `(2+κ) r - κ`. -/
noncomputable def ampSwapped (κ r : ℝ) : ℝ := (2 + κ) * r - κ
/-- Closed form for both lines flipped: `2κ`. -/
def ampDouble (κ : ℝ) : ℝ := 2 * κ
/-- Closed form for one flip, up to the sign `σ`: `σ √(κ(1+κ)) (1/√r - √r)`. -/
noncomputable def ampOneFlip (σ κ r : ℝ) : ℝ :=
  σ * Real.sqrt (κ * (1 + κ)) * (1 / Real.sqrt r - Real.sqrt r)

/-- The amplitude of each of the sixteen configurations. -/
noncomputable def amp (κ R r : ℝ) (h : Config) : ℝ :=
  match family h with
  | .same => ampSame κ R
  | .kept => ampKept κ r
  | .swapped => ampSwapped κ r
  | .double => ampDouble κ
  | .oneFlip => ampOneFlip (flipSign h) κ r
/-- The sum of the squares of the sixteen amplitudes. -/
noncomputable def sumSq (κ R r : ℝ) : ℝ := ∑ h : Config, amp κ R r h ^ 2

/-- The spin sum: one quarter of the sum over the sixteen configurations. -/
noncomputable def spinSum (κ R r : ℝ) : ℝ := sumSq κ R r / 4
/-- The quoted textbook spin average `(1/4) Σ |M|²` of massive Moller scattering at `e = 1`,
in `s, t, u, m` (Berestetskii-Lifshitz-Pitaevskii, as recalled; quoted, not derived here):
`2 [ ((s-2m²)² + (u-2m²)² + 4m² t)/t² + ((s-2m²)² + (t-2m²)² + 4m² u)/u²
  + 2 (s-2m²)(s-6m²)/(t u) ]`. -/
noncomputable def quotedSpin (s t u m : ℝ) : ℝ :=
  2 * (((s - 2 * m ^ 2) ^ 2 + (u - 2 * m ^ 2) ^ 2 + 4 * m ^ 2 * t) / t ^ 2
    + ((s - 2 * m ^ 2) ^ 2 + (t - 2 * m ^ 2) ^ 2 + 4 * m ^ 2 * u) / u ^ 2
    + 2 * (s - 2 * m ^ 2) * (s - 6 * m ^ 2) / (t * u))

/-- Centre-of-mass invariants at momentum `p`, mass `m`, angle `θ`: `s = 4 (p² + m²)`. -/
def cmS (p m : ℝ) : ℝ := 4 * (p ^ 2 + m ^ 2)
/-- `t = -4 p² sin²(θ/2)`. -/
noncomputable def cmT (p θ : ℝ) : ℝ := -4 * p ^ 2 * Real.sin (θ / 2) ^ 2
/-- `u = -4 p² cos²(θ/2)`. -/
noncomputable def cmU (p θ : ℝ) : ℝ := -4 * p ^ 2 * Real.cos (θ / 2) ^ 2
end MarkovScattering.MollerMassive


