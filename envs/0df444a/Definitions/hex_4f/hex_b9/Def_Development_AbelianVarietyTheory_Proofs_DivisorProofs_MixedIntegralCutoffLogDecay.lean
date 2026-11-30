-- Prove2me | Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:40:47.618244+00:00
-- url     : https://prove2.me/theorems/4fb9f2f8-68c3-5024-ba69-8f6c57825a05
-- title:
--   Mixed Integral Cutoff Log Decay
-- statement:
--   Definitions and structural lemmas for Mixed Integral Cutoff Log Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecay.lean

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentialsStatement
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.ShellMass
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
section Meas
variable [MeasurableSpace X] [BorelSpace X]
end Meas
end GlobalTheory.ShellMass
namespace GlobalTheory.ShellMass
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
end GlobalTheory.ShellMass
namespace GlobalTheory.ShellMass
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
variable [MeasurableSpace X] [BorelSpace X]
variable [CompactSpace X] [T2Space X]
end GlobalTheory.ShellMass
namespace GlobalTheory.ShellMass
end GlobalTheory.ShellMass


