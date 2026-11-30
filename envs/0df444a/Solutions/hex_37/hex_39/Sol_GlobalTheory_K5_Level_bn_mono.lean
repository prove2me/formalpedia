-- Prove2me | solution 1 for GlobalTheory.K5.Level.bn_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:23:51.507388+00:00
-- url     : https://prove2.me/submissions/deb1ccde-71ac-439f-941e-179086efb451

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_13.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelOfMemAdjoin
import Theorems.hex_b2.hex_61.Thm_GlobalTheory_K5_Level_bn_le_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Level
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.Level
theorem _root_.solution (T : Tower p Ω) : Monotone (Bn T) :=
  monotone_nat_of_le_succ (bn_le_succ T)
end GlobalTheory.K5.Level
