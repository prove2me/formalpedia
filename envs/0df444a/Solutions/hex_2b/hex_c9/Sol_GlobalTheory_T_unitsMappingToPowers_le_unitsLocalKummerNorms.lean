-- Prove2me | solution 1 for GlobalTheory.T.unitsMappingToPowers_le_unitsLocalKummerNorms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:17:57.949+00:00
-- url     : https://prove2.me/submissions/6ba6ac26-9789-4a6f-87ed-2f8dbb4d2094

import Mathlib
import Definitions.hex_33.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsMappingToPowersLeUnitsLocalKummerNorms
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_d7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsMappingToPowersLeUnitsLocalKummerNormsStatement
import Theorems.hex_0c.hex_d8.Thm_GlobalTheory_CNorm_powSub_le_kNorm_and_kNorm_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ), 0 < p → (∀ (F L : Type) [Field F] [Field L] (φ : F →+* L) (δ : F), powSub p φ ≤ kNorm p φ δ) ∧ ∀ (F L : Type) [Field F] [Field L] (φ : F →+* L) (δ : F), kNorm p (RingHom.id F) δ ≤ kNorm p φ δ := by
  first | exact @GlobalTheory.CNorm.powSub_le_kNorm_and_kNorm_map | exact GlobalTheory.CNorm.powSub_le_kNorm_and_kNorm_map | (intros; apply GlobalTheory.CNorm.powSub_le_kNorm_and_kNorm_map <;> assumption)
end _root_.GlobalTheory.T
