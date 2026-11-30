-- Prove2me | solution 1 for GlobalTheory.CyclotomicQExpansion.eOm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:01:47.176568+00:00
-- url     : https://prove2.me/submissions/989f4687-52c6-4d19-b985-e1220201e5b8

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Theorems.hex_5c.hex_3c.Thm_GlobalTheory_CyclotomicQExpansion_eOm_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion
open GlobalTheory GlobalTheory.CyclotomicQExpansion
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)
namespace GlobalTheory.CyclotomicQExpansion
theorem _root_.solution : eOm ε 0 = 1 := by
  apply ε.injective
  rw [eOm_spec, map_one]; simp
end GlobalTheory.CyclotomicQExpansion
