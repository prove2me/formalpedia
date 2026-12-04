-- Prove2me | solution 1 for GlobalTheory.DetInv.ringHom_eq_of_eq_on_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:24:59.140352+00:00
-- url     : https://prove2.me/submissions/53b7d016-dab8-4a57-9a9d-022b63179459

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrank
import Definitions.hex_a5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecondStatement
import Definitions.hex_b8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundThirdStatement
import Definitions.hex_cc.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiEmbeddingDeterminantPropertyStatement
import Definitions.hex_0f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantValuationStatement
import Definitions.hex_a5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjoinEqTopPadicInt
import Definitions.hex_e7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntRingHomExtOfIsHausdorff
import Definitions.hex_93.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrEmbeddingDeterminantValue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_93.hex_39.Thm_GlobalTheory_padicInt_ringHom_ext_of_isHausdorff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
    [IsHausdorff (Ideal.span {(p : O)}) O] {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ]
    {α : Λ} (hα : Algebra.adjoin ℤ_[p] {α} = ⊤) (σ τ : Λ →+* O) (h : σ α = τ α) : σ = τ := by
  have hbase : σ.comp (algebraMap ℤ_[p] Λ) = τ.comp (algebraMap ℤ_[p] Λ) :=
    GlobalTheory.padicInt_ringHom_ext_of_isHausdorff p O _ _
  ext x
  have hx : x ∈ Algebra.adjoin ℤ_[p] {α} := hα ▸ Algebra.mem_top
  refine Algebra.adjoin_induction (fun y hy => ?_) (fun r => ?_) (fun y z _ _ hy hz => ?_)
    (fun y z _ _ hy hz => ?_) hx
  · rw [Set.mem_singleton_iff.1 hy]; exact h
  · exact congrArg (fun f : ℤ_[p] →+* O => f r) hbase
  · rw [map_add, map_add, hy, hz]
  · rw [map_mul, map_mul, hy, hz]
end GlobalTheory.DetInv
