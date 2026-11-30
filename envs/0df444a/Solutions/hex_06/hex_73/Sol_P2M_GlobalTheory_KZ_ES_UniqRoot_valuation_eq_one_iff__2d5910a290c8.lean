-- Prove2me | solution 1 for P2M_GlobalTheory_KZ_ES_UniqRoot_valuation_eq_one_iff__2d5910a290c8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:48:55.320222+00:00
-- url     : https://prove2.me/submissions/34b5f062-f24d-4697-8df2-b8321e53ba92

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_8e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevel
import Definitions.hex_52.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussExtensionUniqueOfGaussStatement
import Definitions.hex_5b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetSpanPrincipalCongruenceLevelFunctionStatement
import Definitions.hex_53.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationUniqueOnLthRootLevelFields
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.UniqRoot
namespace GlobalTheory.KZ.ES.UniqRoot
theorem _root_.solution {K : Type} [Field K] (W : ValuationSubring K) (x : K) :
    W.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ W ∧ x⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀]
  constructor
  · intro h
    refine ⟨?_, h.le, by rw [h, inv_one]⟩
    rintro rfl
    simp at h
  · rintro ⟨h0, h1, h2⟩
    have hp : 0 < W.valuation x := zero_lt_iff.2 ((map_ne_zero _).2 h0)
    exact le_antisymm h1 ((inv_le_one₀ hp).1 h2)
end GlobalTheory.KZ.ES.UniqRoot
