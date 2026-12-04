-- Prove2me | solution 1 for GlobalTheory.QhtUnip.conj_mulVec_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:30:18.953561+00:00
-- url     : https://prove2.me/submissions/9e871db8-fb1c-40b2-9fbf-7e85dab9935d

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_e0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetAdaptedBasisStatement
import Definitions.hex_76.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsPreserveGramMatrixStatement
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisMulHeisStatement
import Definitions.hex_b5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsMultiplicativeConjugationStatement
import Definitions.hex_cd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordsHeisenberg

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.QhtUnip
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.QhtUnip
theorem _root_.solution {n : ℕ} {P M : Matrix (Fin n) (Fin n) (AE F E)} (hP : IsUnit P.det)
    {v v' : Fin n → AE F E} (h : M *ᵥ (P *ᵥ v) = P *ᵥ v') : (P⁻¹ * M * P) *ᵥ v = v' := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec]
end GlobalTheory.QhtUnip
