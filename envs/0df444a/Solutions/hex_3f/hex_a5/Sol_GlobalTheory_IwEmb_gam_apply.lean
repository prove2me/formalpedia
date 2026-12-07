-- Prove2me | solution 1 for GlobalTheory.IwEmb.gam_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:55:55.482119+00:00
-- url     : https://prove2.me/submissions/66ab4c8b-584b-47b4-9399-b32e83480309

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_56.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedBis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IwEmb
open Matrix GlobalTheory.LeviElem
variable {A : Type} [CommRing A] {b : ℕ} {x y : Fin (b + 2) → A} {ι : Matrix (Fin (b + 2)) (Fin b) A}
  {Q : Matrix (Fin b ⊕ Fin 2) (Fin (b + 2)) A}
namespace GlobalTheory.IwEmb
theorem _root_.solution (X : Matrix (Fin (b + 2)) (Fin (b + 2)) A) (i j : Fin b) :
    gam Q ι X i j = (Q *ᵥ (X *ᵥ (ι *ᵥ Pi.single j 1))) (Sum.inl i) := by
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl
end GlobalTheory.IwEmb
