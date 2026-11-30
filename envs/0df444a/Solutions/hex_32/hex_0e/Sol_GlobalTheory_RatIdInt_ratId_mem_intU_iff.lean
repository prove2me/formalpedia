-- Prove2me | solution 1 for GlobalTheory.RatIdInt.ratId_mem_intU_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:21:03.530054+00:00
-- url     : https://prove2.me/submissions/0b63bebf-2b4f-4ec8-9d1f-c3035a9a4ffd

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ff.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalIdeleIntegralIffUnit
import Theorems.hex_d0.hex_5d.Thm_GlobalTheory_RatIdInt_mem_RInt_iff_isIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open GlobalTheory GlobalTheory.RatIdInt
namespace GlobalTheory.RatIdInt
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (a : Lˣ),
    ratId ℚ L a ∈ intU ℚ L ↔ IsIntegral ℤ (a : L) ∧ IsIntegral ℤ ((a⁻¹ : Lˣ) : L) := by
  intro L _ _ a
  rw [intU, Submonoid.mem_units_iff, ← map_inv]
  exact and_congr (mem_RInt_iff_isIntegral L (a : L)) (mem_RInt_iff_isIntegral L ((a⁻¹ : Lˣ) : L))
end GlobalTheory.RatIdInt
