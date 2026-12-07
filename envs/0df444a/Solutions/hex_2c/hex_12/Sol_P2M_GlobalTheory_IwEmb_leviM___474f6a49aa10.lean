-- Prove2me | solution 1 for P2M_GlobalTheory_IwEmb_leviM___474f6a49aa10
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:09.060484+00:00
-- url     : https://prove2.me/submissions/587a3246-4adf-4f12-b7d1-41d3b3767f9e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_56.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedBis
import Theorems.hex_9b.hex_a2.Thm_P2M_GlobalTheory_IwEmb_frame___4b16922ca49a
import Theorems.hex_18.hex_ec.Thm_P2M_GlobalTheory_IwEmb_Q___6edf8631d81a
import Theorems.hex_a8.hex_c8.Thm_P2M_GlobalTheory_IwEmb_blk___a92d1b284117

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
theorem _root_.solution (hQP : Q * frame x y ι = 1) (G : Matrix (Fin b) (Fin b) A) (t s : A) (z : Fin b → A) :
    leviM x y ι Q G t s *ᵥ (ι *ᵥ z) = ι *ᵥ (G *ᵥ z) := by
  rw [leviM, ← mulVec_mulVec, ← mulVec_mulVec, Q_ι hQP, blk_ι, frame_ι]
end GlobalTheory.IwEmb
