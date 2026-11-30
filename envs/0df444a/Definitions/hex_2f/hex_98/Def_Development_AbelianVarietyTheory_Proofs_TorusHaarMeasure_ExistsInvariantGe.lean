-- Prove2me | Definitions.hex_2f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsInvariantGe
-- name    : Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsInvariantGe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:43:17.712531+00:00
-- url     : https://prove2.me/theorems/2f9864a2-5287-5950-bf58-243e7ae2aa7e
-- title:
--   Exists Invariant Ge
-- statement:
--   Definitions and structural lemmas for Exists Invariant Ge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ExistsInvariantGe.lean

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_89.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicThreshold
import Definitions.hex_bd.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_CMTypeLowModes
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_05.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurablePhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.FinVolModes
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.CMTypeLowModes (IsInvariant TwoBounds PointBound NoModesBelow LowModes Inputs)
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
def Covers (X : Data E r) (x y : Frame X.Ψ r) : Prop :=
  y ∈ X.dom ∧ X.la1 y = X.la1 x ∧ ∀ ξ, X.IsIso ξ → ∃ ξ', X.IsIso ξ' ∧ X.tt ξ' y = X.tt ξ x
def hull (X : Data E r) (ps : Frame X.Ψ r → ℝ) (x : Frame X.Ψ r) : ℝ :=
  sSup (ps '' {y | Covers X x y})
end
end GlobalTheory.FinVolModes


