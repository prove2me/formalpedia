-- Prove2me | Definitions.hex_bc.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_RowMuNull
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_RowMuNull
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:19:11.392367+00:00
-- url     : https://prove2.me/theorems/bc3b2c20-f601-5fc4-9163-67804d61f012
-- title:
--   Row Mu Null
-- statement:
--   Definitions and structural lemmas for Row Mu Null, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/RowMuNull.lean

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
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
namespace UpperTheory.Gal.productCup_of_system
section
variable {d : ℕ} {S E : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup E] [Module ℂ E] (T : Sys d S E)
end
end UpperTheory.Gal.productCup_of_system


