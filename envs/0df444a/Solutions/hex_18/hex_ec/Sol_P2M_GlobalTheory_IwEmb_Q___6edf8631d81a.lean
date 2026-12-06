-- Prove2me | solution 1 for P2M_GlobalTheory_IwEmb_Q___6edf8631d81a
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T00:52:49.20711+00:00
-- url     : https://prove2.me/submissions/2c3743d4-a309-4b2f-b644-8aadb4dc0c2b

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

theorem solution (hQP : Q * frame x y ι = 1) (z : Fin b → A) : Q *ᵥ (ι *ᵥ z) = Sum.elim z 0 := by
  have hz : frame x y ι *ᵥ Sum.elim z 0 = ι *ᵥ z := by
    ext i
    simp [frame, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [← hz, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
