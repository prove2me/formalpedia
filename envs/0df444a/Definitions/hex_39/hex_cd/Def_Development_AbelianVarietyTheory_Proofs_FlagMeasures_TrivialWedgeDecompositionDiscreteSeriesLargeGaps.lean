-- Prove2me | Definitions.hex_39.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialWedgeDecompositionDiscreteSeriesLargeGaps
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialWedgeDecompositionDiscreteSeriesLargeGaps
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:48:40.305467+00:00
-- url     : https://prove2.me/theorems/39cdc511-bc66-5130-8917-90933d1063a1
-- title:
--   Trivial Wedge Decomposition Discrete Series Large Gaps
-- statement:
--   Definitions and structural lemmas for Trivial Wedge Decomposition Discrete Series Large Gaps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrivialWedgeDecompositionDiscreteSeriesLargeGaps.lean

import Mathlib
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_f6.hex_b1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_PieriTensorDecompositionStatement
import Definitions.hex_f8.hex_32.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionParametersStatement
import Definitions.hex_99.hex_d8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesParameterUniqueStatement
import Definitions.hex_35.hex_f1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionInjectiveParameters
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.TrivWedge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section equiv
variable {R R' : Rep k r}
end equiv
instance subZero_subsingleton (n : ℕ) : Subsingleton (Sub n 0) :=
  ⟨fun I J => Subtype.ext (by rw [Finset.card_eq_zero.mp I.2, Finset.card_eq_zero.mp J.2])⟩
end GlobalTheory.TrivWedge
namespace GlobalTheory.TrivWedge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
instance subZero_unique (n : ℕ) : Unique (Sub n 0) where
  default := ⟨∅, Finset.card_empty⟩
  uniq _ := Subsingleton.elim _ _
end GlobalTheory.TrivWedge
namespace GlobalTheory.TrivWedge
end GlobalTheory.TrivWedge


