-- Prove2me | solution 1 for GlobalTheory.CyclotomicQExpansion.ThnEx.kmap_SL_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:39:58.133973+00:00
-- url     : https://prove2.me/submissions/500e3435-e107-4d97-8027-ed36a68d8e3e

import Mathlib
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThNSpec
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegrality
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFunctionalOddWeightOddPrimeStatement
import Definitions.hex_db.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeDiamondAction
import Theorems.hex_ac.hex_73.Thm_GlobalTheory_CyclotomicQExpansion_ThnEx_toGQ_coe
import Theorems.hex_c7.hex_d6.Thm_GlobalTheory_KZ_KmapA_kmap_mem_A


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open Matrix GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
noncomputable section
open GlobalTheory GlobalTheory.CyclotomicQExpansion GlobalTheory.CyclotomicQExpansion.ThnEx
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.CyclotomicQExpansion.ThnEx
theorem _root_.solution (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (σ : SL(2, ℤ)) :
    ∀ a ∈ X.A l, X.kmap l (X.sl (toGQ (σ : Matrix (Fin 2) (Fin 2) ℤ))).toRingEquiv a ∈ X.A l := by
  apply KmapA.kmap_mem_A
  intro W hW
  refine ⟨fun c => ?_, ?_⟩
  · rw [ValuationSubring.mem_comap]
    change X.sl _ (algebraMap Ω X.K c) ∈ W
    rw [AlgEquiv.commutes]; exact hW.1 c
  · rw [ValuationSubring.mem_comap]
    change X.sl _ X.jK ∈ W
    rw [toGQ_coe, X.j_inv]; exact hW.2
end GlobalTheory.CyclotomicQExpansion.ThnEx
