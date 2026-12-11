-- Prove2me | Definitions.hex_83.hex_86.Def_SingularityLab_C2Context_Geometry_C2CausalDefs
-- name    : SingularityLab_C2Context_Geometry_C2CausalDefs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:15:14.426914+00:00
-- url     : https://prove2.me/theorems/83868943-4a5e-554e-a133-2aa434792f5d
-- title:
--   Actual piecewise future causal and timelike curve relations
-- statement:
--   The retained definitions describe future causal and timelike C¹ pieces in the actual C² metric, their finite piecewise composition, and causal or chronological reachability inside a specified ambient region.
--
--   Each relation is witnessed by actual curve data with its own parameter and image conditions; the common metric and time orientation determine the causal inequalities.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2CausalDefs.lean, retained declarations within lines 37–124. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2CausalDefs.lean#L37-L124. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs




namespace SingularityLab.Geometry

open Set

/-- (Construction, metric-free) `c` is piecewise-`Q` on `[a,b]`: a finite concatenation of
`Q`-pieces on consecutive closed intervals, `c` agreeing in `X` with each piece on its whole
closed interval. -/
inductive PWC2 {X : Type*} (Q : (ℝ → X) → ℝ → ℝ → Prop) (c : ℝ → X) : ℝ → ℝ → Prop
  | piece {a b : ℝ} (σ : ℝ → X) (hσ : Q σ a b) (heq : EqOn c σ (Icc a b)) : PWC2 Q c a b
  | trans {a b d : ℝ} : PWC2 Q c a b → PWC2 Q c b d → PWC2 Q c a d





namespace LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)







/-- (Construction) `σ` is an actual `C¹` future-directed causal curve on `[a,b]`. -/
def IsFutureCausalC1On (σ : ℝ → X) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ContinuousAt σ t ∧ ContDiffAt ℝ 1 (fun r => chartAt E (σ t) (σ r)) t ∧
    vel (E := E) σ t ≠ 0 ∧ S.gA σ (vel σ) (vel σ) t ≤ 0 ∧ S.IsFutureVecC2 (σ t) (vel σ t)


/-- (Construction) a non-degenerate actual `C¹` future timelike piece. -/
def TLPiece (σ : ℝ → X) (a b : ℝ) : Prop := a < b ∧ S.IsFutureTimelikeC1On σ a b

/-- (Construction) a non-degenerate actual `C¹` future causal piece. -/
def CCPiece (σ : ℝ → X) (a b : ℝ) : Prop := a < b ∧ S.IsFutureCausalC1On σ a b

/-- (Construction) actual finite piecewise `C¹` future timelike curve. -/
def IsPWFutureTimelikeC2 (c : ℝ → X) (a b : ℝ) : Prop := PWC2 (fun σ s t => S.TLPiece σ s t) c a b

/-- (Construction) actual finite piecewise `C¹` future causal curve. -/
def IsPWFutureCausalC2 (c : ℝ → X) (a b : ℝ) : Prop := PWC2 (fun σ s t => S.CCPiece σ s t) c a b











/-- (Construction) `x ≪ y` inside `R`: an actual finite piecewise `C¹` future timelike
connection with all values in `R`. -/
def ChronIn (R : Set X) (x y : X) : Prop :=
  ∃ (c : ℝ → X) (a b : ℝ), S.IsPWFutureTimelikeC2 c a b ∧ c a = x ∧ c b = y ∧
    ∀ t ∈ Icc a b, c t ∈ R

/-- (Construction) `x ≤ y` inside `R`: `x = y`, or an actual finite piecewise `C¹` (nonzero)
future causal connection with all values in `R`. -/
def CausIn (R : Set X) (x y : X) : Prop :=
  x = y ∨ ∃ (c : ℝ → X) (a b : ℝ), S.IsPWFutureCausalC2 c a b ∧ c a = x ∧ c b = y ∧
    ∀ t ∈ Icc a b, c t ∈ R

end LorentzSpacetimeC2

end SingularityLab.Geometry


