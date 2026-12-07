-- Prove2me | solution 1 for GlobalTheory.IwEmb.leviM_mulVec_x
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:56:02.773788+00:00
-- url     : https://prove2.me/submissions/891386b5-5570-4acd-bdbe-46a7aa959b99

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_56.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedBis
import Theorems.hex_4e.hex_fc.Thm_GlobalTheory_IwEmb_frame_alt
import Theorems.hex_1c.hex_6c.Thm_GlobalTheory_IwEmb_frame_inverse_mulVec_x
import Theorems.hex_ca.hex_f4.Thm_GlobalTheory_IwEmb_block_matrix_mulVec_basis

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
theorem _root_.solution (hQP : Q * frame x y ι = 1) (G : Matrix (Fin b) (Fin b) A) (t s : A) :
    leviM x y ι Q G t s *ᵥ x = t • x := by
  rw [leviM, ← mulVec_mulVec, ← mulVec_mulVec, frame_inverse_mulVec_x hQP, block_matrix_mulVec_basis, mulVec_smul, frame_alt]
end GlobalTheory.IwEmb
