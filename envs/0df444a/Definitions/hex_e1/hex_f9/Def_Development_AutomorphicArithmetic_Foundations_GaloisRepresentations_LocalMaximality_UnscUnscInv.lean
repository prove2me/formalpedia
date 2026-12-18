-- Prove2me | Definitions.hex_e1.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_UnscUnscInv
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_UnscUnscInv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:21:06.282769+00:00
-- url     : https://prove2.me/theorems/e1f9b61e-72bf-5669-a150-952bc5d71cc8
-- title:
--   Unsc Unsc Inv
-- statement:
--   Definitions and structural lemmas for Unsc Unsc Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/UnscUnscInv.lean

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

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
section
variable {S E κ : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup E] [Module ℂ E]
  (act : S →ₐ[ℂ] Module.End ℂ E)
variable [LinearOrder κ]
end


