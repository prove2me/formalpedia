-- Prove2me | Definitions.hex_9a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalInverseFstProd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalInverseFstProd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T17:27:13.964412+00:00
-- url     : https://prove2.me/theorems/9af79d30-718a-55ef-b2f9-a4ac4ac0ae3b
-- title:
--   Exists Local Inverse Fst Prod
-- statement:
--   Definitions and structural lemmas for Exists Local Inverse Fst Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalInverseFstProd.lean

import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory GlobalTheory.ChernReg
open scoped ContDiff
namespace GlobalTheory.LocalInverseProduct
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
end GlobalTheory.LocalInverseProduct
namespace GlobalTheory
end GlobalTheory


