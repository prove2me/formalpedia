-- Prove2me | Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentials
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentials
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:22:57.909808+00:00
-- url     : https://prove2.me/theorems/b8ea2661-03f8-5af9-830c-b6c718bf942f
-- title:
--   Mixed Integral Bound Scaled Potentials
-- statement:
--   Definitions and structural lemmas for Mixed Integral Bound Scaled Potentials, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundScaledPotentials.lean

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentialsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory
noncomputable section
namespace GlobalTheory.PotOsc
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
end GlobalTheory.PotOsc


