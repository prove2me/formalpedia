-- Prove2me | solution 2 for GlobalTheory.T.constantCoeff_xi_eq_root_sub_one_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:28.484496+00:00
-- url     : https://prove2.me/submissions/cee6fe39-b890-443d-88f4-06cce54cdaf7

import Mathlib
import Definitions.hex_d2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffXiEqRootSubOnePow
import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_13.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffXiEqRootSubOnePowStatement
import Theorems.hex_68.hex_6d.Thm_GlobalTheory_Sandwich_constantCoeff_xi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (ε : PreTilt O p), WittVector.constantCoeff (GlobalTheory.Sandwich.xi ε) = (GlobalTheory.Sandwich.root ε - 1) ^ (p - 1) := by
  first | exact @GlobalTheory.Sandwich.constantCoeff_xi | exact GlobalTheory.Sandwich.constantCoeff_xi | (intros; apply GlobalTheory.Sandwich.constantCoeff_xi <;> assumption)
end _root_.GlobalTheory.T
