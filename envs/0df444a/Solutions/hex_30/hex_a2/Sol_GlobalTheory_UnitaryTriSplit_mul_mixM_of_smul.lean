-- Prove2me | solution 1 for GlobalTheory.UnitaryTriSplit.mul_mixM_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:32:38.203487+00:00
-- url     : https://prove2.me/submissions/b4ebbdda-a7f8-49d4-a3aa-b24ab3f03831

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPlaceDecomposition
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_da.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesLeftStatement
import Definitions.hex_7c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesRightStatement
import Definitions.hex_37.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLocalFactorFinitePlace
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.UnitaryTriSplit
open Matrix GlobalTheory.UnitaryPlaceSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnitaryTriSplit
theorem _root_.solution {n d : ℕ} (e : AF F) (H : Matrix (Fin d) (Fin d) (AE F E))
    {γ : Matrix (Fin n) (Fin d) (AE F E)} (hγ : e • γ = 0) : γ * (mixM (1 - e) H)ᵀ = γ * Hᵀ := by
  have h1 : e • (γ * Hᵀ) = 0 := by rw [← Matrix.smul_mul, hγ, Matrix.zero_mul]
  rw [mixM, sub_sub_cancel, transpose_add, transpose_smul, transpose_smul, transpose_one, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_one, hγ, add_zero, sub_smul, one_smul, h1, sub_zero]
end GlobalTheory.UnitaryTriSplit
