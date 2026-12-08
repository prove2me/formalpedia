-- Prove2me | Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T17:24:57.688608+00:00
-- url     : https://prove2.me/theorems/ef2ded8d-5b2a-5b79-b709-74429dd8f610
-- title:
--   Hol Spray Apply
-- statement:
--   Definitions and structural lemmas for Hol Spray Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HolSprayApply.lean

import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates
namespace GlobalTheory.ChernReg
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
def holSpray (b : V d → Matrix (Fin d) (Fin d) ℂ) (f : V d × V d → E) (q : V d × V d) : E :=
  GlobalTheory.del f q (q.2, -christoffel b q.1 q.2)
end GlobalTheory.ChernReg


