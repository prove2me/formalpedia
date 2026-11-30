-- Prove2me | Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoinConvBdd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoinConvBdd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:38:03.085089+00:00
-- url     : https://prove2.me/theorems/b419bf99-b95d-5633-abdb-94c90e009f63
-- title:
--   Poin Conv Bdd
-- statement:
--   Definitions and structural lemmas for Poin Conv Bdd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoinConvBdd.lean

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_2a.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPf
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory
open scoped ENNReal
namespace GlobalTheory.PoinSumBound
open Topology Filter ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open scoped Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
def SumBd (X : Data E r) (x0 : Frame X.Ψ r) (s : ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x, IsOrth X x →
    ∑' γ : X.Γ, ENNReal.ofReal (Real.exp (-(s * GlobalTheory.Up.rhX X x0 (lact γ.1 x)))) ≤ C
def HypS (X : Data E r) (x0 : Frame X.Ψ r) (la : Wt X.Ψ r) (W : Frame X.Ψ r → ℝ≥0∞) (bb : ℝ)
    (F : V (nd X) → ℂ) (P : Frame X.Ψ r → ℂ) : Prop :=
  IsOrth X x0 ∧ PropDisc X ∧ IsMetricW X la W ∧ WLower X la W ∧
    (0 < bb ∧ SumBd X x0 (bb / 2)) ∧ DifferentiableOn ℂ F (OmF X x0) ∧ InAt X x0 W bb F ∧
    IsBEq X la P ∧ ∀ z ∈ OmF X x0, P (cpt X x0 z) = F z
end
end GlobalTheory.PoinSumBound
namespace GlobalTheory.PoinSumBound
open Topology Filter ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open scoped Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end
end GlobalTheory.PoinSumBound
namespace GlobalTheory.PoinSumBound
open Topology Filter ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
open scoped Matrix ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end
end GlobalTheory.PoinSumBound


