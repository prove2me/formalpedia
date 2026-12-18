-- Prove2me | Definitions.hex_d8.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PKapInd
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PKapInd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:36:31.930061+00:00
-- url     : https://prove2.me/theorems/d8c9595b-f347-59ec-9646-6b1a70ee126d
-- title:
--   PKap Ind
-- statement:
--   Definitions and structural lemmas for PKap Ind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PKapInd.lean

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct
set_option autoImplicit false
namespace UpperTheory.Gal.productCup_of_system
def rho0 {d : ℕ} {K : Type} [Field K] (y : Fin (d + 1) → K) :
    Fin (d + 1) ⊕ₗ Mi d → Fin (d + 1) → K := fun t => Sum.elim (fun i => Pi.single i 1)
  (fun l m => (if m = (ofLex l).1 then y m * y (ofLex l).2 else 0) -
    if m = (ofLex l).2 then y m * y (ofLex l).1 else 0) (ofLex t)
end UpperTheory.Gal.productCup_of_system


