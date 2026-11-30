-- Prove2me | solution 1 for GroundTheory.LocalField.of_localReciprocityAbelian_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:06:41.438991+00:00
-- url     : https://prove2.me/submissions/2dfe3a30-4aa9-49c9-acd5-a5539d1f9922

import Mathlib
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
  [IsMulCommutative (L ≃ₐ[K] L)]
namespace GroundTheory.LocalField
theorem _root_.solution (x : Kˣ ⧸ (normUnits K L).range) :
    Abelianization.of ((localReciprocityAbelian L).symm x) = (localReciprocity L).symm x := by
  rw [MulEquiv.eq_symm_apply]
  exact (localReciprocityAbelian L).apply_symm_apply x
end GroundTheory.LocalField
