-- Prove2me | solution 1 for GlobalTheory.UnitDet.exists_imag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:26:01.441735+00:00
-- url     : https://prove2.me/submissions/b270287e-b382-43f6-b2cc-9506de756383

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_b6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SmulMemOfIsIntegral
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryWithDeterminant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitDet
namespace GlobalTheory.UnitDet
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] :
    ∃ ξ : E, ξ ≠ 0 ∧ IsCMField.complexConj E ξ = -ξ := by
  obtain ⟨t, ht⟩ := DFunLike.ne_iff.mp (IsCMField.complexConj_ne_one E)
  refine ⟨t - IsCMField.complexConj E t, sub_ne_zero.2 (fun h => ht h.symm), ?_⟩
  simp [IsCMField.complexConj_apply_apply]
end GlobalTheory.UnitDet
