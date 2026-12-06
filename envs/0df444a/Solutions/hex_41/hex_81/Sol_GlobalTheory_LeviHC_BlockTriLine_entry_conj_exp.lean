-- Prove2me | solution 1 for GlobalTheory.LeviHC.BlockTriLine.entry_conj_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:57:25.989579+00:00
-- url     : https://prove2.me/submissions/fcab8da8-b199-4c73-97af-080218cebc1c

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_74.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeBlockConjugate
import Theorems.hex_5a.hex_27.Thm_GlobalTheory_LeviHC_BlockTriLine_entry_exp_sub_one
import Theorems.hex_88.hex_07.Thm_GlobalTheory_LeviHC_BlockTriLine_conj_exp
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_6d.hex_59.Thm_GlobalTheory_SiegelSet_conj_exp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.BlockTriLine
open NormedSpace
namespace GlobalTheory.LeviHC.BlockTriLine
theorem _root_.solution {n m : ℕ} (R : Matrix (Fin m) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin m) ℂ) (hQR : Q * R = 1)
    (hRQ : R * Q = 1) (b : Fin m → ℕ) (s : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : ∀ i j, b j < b i + s → (R * Z * Q) i j = 0) (t : ℝ) :
    ∀ i j, b j < b i + s → (R * (exp (t • Z) - 1) * Q : Matrix (Fin m) (Fin m) ℂ) i j = 0 := by
  have e : (R * (exp (t • Z) - 1) * Q : Matrix (Fin m) (Fin m) ℂ) = exp (t • (R * Z * Q)) - 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hRQ, conj_exp R Q hQR hRQ]
    congr 2
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  refine entry_exp_sub_one b s _ fun i j hij => ?_
  rw [Matrix.smul_apply, hZ i j hij, smul_zero]
end GlobalTheory.LeviHC.BlockTriLine
