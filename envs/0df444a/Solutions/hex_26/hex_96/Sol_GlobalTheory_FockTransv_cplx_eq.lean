-- Prove2me | solution 1 for GlobalTheory.FockTransv.cplx_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:28:05.292616+00:00
-- url     : https://prove2.me/submissions/c727a598-71ca-4756-84a3-064c7f550f41

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_20.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueArchimedeanMatrixAdeleExtensionOfCom
import Definitions.hex_a9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlace
import Definitions.hex_00.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTraceSymplecticFormOrthonormalFrames
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockVacuumGaussianFrames
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_44.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairExistsArchimedeanTranslates
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3f.hex_4d.Thm_GlobalTheory_FockVacuum_cplx_apply
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_4a.hex_8a.Thm_GlobalTheory_SympFrames_jm_eq_diagonal
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_SympFrames_lineSign_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.FockTransv
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.FockVacuum
namespace GlobalTheory.FockTransv
theorem _root_.solution {ι : Type} {P Q R S : ℕ} (c : ι → Matrix (Ix P Q) (Ix R S) ℂ) (w : ι) :
    cplx ι P Q R S c w = Complex.I • (Jm P Q * c w * (Jm R S)ᵀ) := by
  ext a b
  rw [cplx_apply, GlobalTheory.SympFrames.jm_eq_diagonal, GlobalTheory.SympFrames.jm_eq_diagonal, Matrix.diagonal_transpose,
    Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, GlobalTheory.SympFrames.lineSign_eq, smul_eq_mul]
  ring
end GlobalTheory.FockTransv
