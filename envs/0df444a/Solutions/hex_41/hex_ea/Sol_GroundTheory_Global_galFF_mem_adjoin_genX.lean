-- Prove2me | solution 1 for GroundTheory.Global.galFF_mem_adjoin_genX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:11:38.742656+00:00
-- url     : https://prove2.me/submissions/ada4d386-dbbd-4c96-b0b7-ed93725a1ff6

import Mathlib
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
import Theorems.hex_4b.hex_ad.Thm_GroundTheory_Global_galFF_ratEmb
import Theorems.hex_67.hex_3c.Thm_GroundTheory_Arith_Abelian_fieldRange_ratEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] (E : WeierstrassCurve F)
namespace GroundTheory.Global
theorem _root_.solution (g : Ω ≃ₐ[F] Ω) {a : (E.baseChange Ω).toAffine.FunctionField}
    (ha : a ∈ Ω⟮genX (E.baseChange Ω)⟯) : galFF E g a ∈ Ω⟮genX (E.baseChange Ω)⟯ := by
  rw [← fieldRange_ratEmb] at ha ⊢
  obtain ⟨r, rfl⟩ := ha
  exact ⟨_, (galFF_ratEmb E g r).symm⟩
end GroundTheory.Global
