-- Prove2me | Definitions.hex_7f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarCommPullbackOfSmoothDelDbar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarCommPullbackOfSmoothDelDbar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:01:25.029728+00:00
-- url     : https://prove2.me/theorems/7fd05033-7067-5daf-9ffd-8050b804687b
-- title:
--   Del Dbar Comm Pullback Of Smooth Del Dbar
-- statement:
--   Definitions and structural lemmas for Del Dbar Comm Pullback Of Smooth Del Dbar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelDbarCommPullbackOfSmoothDelDbar.lean

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocalStatement
import Definitions.hex_d0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarChainRuleHolomorphicPullbackStatement
import Definitions.hex_b9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasPullbackEqChartExpressionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff ComplexConjugate Topology
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CxForm.HolAtlas
variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {n n' : ℕ} (A : HolAtlas M n) (A' : HolAtlas M' n')
end GlobalTheory.CxForm.HolAtlas


