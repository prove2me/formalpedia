-- Prove2me | solution 1 for GlobalTheory.DblVacGauss.nbU_mem_KD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T19:07:06.190936+00:00
-- url     : https://prove2.me/submissions/00081688-e3a9-4f4f-a20c-027a5a9c4773

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumStabilizerGaussDecompositionBigCell
import Theorems.hex_9d.hex_f3.Thm_GlobalTheory_DblVacGauss_matD_nbU
import Theorems.hex_2f.hex_53.Thm_GlobalTheory_DblVacGauss_matD_nbU_inv
import Theorems.hex_bf.hex_0b.Thm_GlobalTheory_DblVacGauss_nb_mulVec_mem
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_DblVacGauss_nb_sub_one
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacGauss
open GlobalTheory.DblVac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {σ : E →ₐ[F] E} {d : ℕ} {W : Spc F E d} {v : Pl F}
namespace GlobalTheory.DblVacGauss
theorem _root_.solution (Z : Matrix (Fin d) (Fin d) (AE F E))
    (hZ : Zᵀ * incM F W.J + incM F W.J * Z.map (cA σ) = 0)
    (hs : ∀ u, evFin F v u = 0 → u • Z = 0)
    (hl : ∀ w ∈ GlobalTheory.InertSph.latAt W v, Z *ᵥ w ∈ GlobalTheory.InertSph.latAt W v) : nbU σ W Z hZ ∈ KD σ W v := by
  refine ⟨fun u hu => ?_, fun z hz => ⟨?_, ?_⟩⟩
  · rw [matD_nbU, nb_sub_one, Matrix.fromBlocks_smul, smul_neg, hs u hu, neg_zero, Matrix.fromBlocks_zero]
  · rw [matD_nbU]; exact nb_mulVec_mem hl z hz
  · rw [matD_nbU_inv]
    refine nb_mulVec_mem (fun w hw => ?_) z hz
    rw [Matrix.neg_mulVec]; exact neg_mem (hl w hw)
end GlobalTheory.DblVacGauss
