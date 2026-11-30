-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QL.PsiVolume.measurableSet_psiSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:45:22.09822+00:00
-- url     : https://prove2.me/submissions/bba6dfe9-f544-441b-8722-5cdc2afcf89c

import Definitions.hex_55.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InstBorelGL
import Definitions.hex_22.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BlockMatrixMulBlocks
import Definitions.hex_bc.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicElementBlocks
import Definitions.hex_ce.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalFieldUniformizerNormProperties
import Definitions.hex_07.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalFieldTopologyNormBallsStatement
import Definitions.hex_7a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixAdditiveHaarNormalizedStatement
import Definitions.hex_3d.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasureInvertibleIntegralMatricesStatement
import Definitions.hex_76.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_WeilIntegralUnipotentLeviFormula
import Theorems.hex_db.hex_a7.Thm_GlobalTheory_CompanionTheory_QL_PsiVolume_measurableSet_IIset
import Theorems.hex_1f.hex_9c.Thm_GlobalTheory_CompanionTheory_QL_PsiVolume_measurableSet_Jset
import Theorems.hex_1c.hex_31.Thm_GlobalTheory_T_matrix_additive_haar_normalized


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL
open scoped ComplexConjugate ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QL GlobalTheory.CompanionTheory.QL.PsiVolume
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {q : ℕ}
namespace GlobalTheory.CompanionTheory.QL.PsiVolume
theorem _root_.solution (hLF : LF O ϖ nrm q) {r d c : ℕ} (B : Matrix (Fin r) (Fin c) F)
    (m : GL (Fin c) F) :
    MeasurableSet (psiSet O ϖ B m : Set (Matrix (Fin (r + d)) (Fin (r + c)) F)) := by
  haveI hB : ∀ n k : ℕ, BorelSpace (Matrix (Fin n) (Fin k) F) :=
    fun n k => (GlobalTheory.T.matrix_additive_haar_normalized hLF n k).1
  have hI : ∀ n k : ℕ, MeasurableSet (intMat O n k) :=
    fun n k => (GlobalTheory.T.matrix_additive_haar_normalized hLF n k).2.1.measurableSet
  have c1 : Continuous (fun x : Matrix (Fin (r + d)) (Fin (r + c)) F => bAA x) :=
    continuous_id.matrix_submatrix _ _
  have c2 : Continuous (fun x : Matrix (Fin (r + d)) (Fin (r + c)) F => bAD x) :=
    continuous_id.matrix_submatrix _ _
  have c3 : Continuous (fun x : Matrix (Fin (r + d)) (Fin (r + c)) F => bDA x) :=
    continuous_id.matrix_submatrix _ _
  have c4 : Continuous (fun x : Matrix (Fin (r + d)) (Fin (r + c)) F => bDD x) :=
    continuous_id.matrix_submatrix _ _
  have c5 : Continuous (fun x : Matrix (Fin (r + d)) (Fin (r + c)) F =>
      bAA x * B + bAD x * (m : Matrix (Fin c) (Fin c) F)) :=
    (c1.matrix_mul continuous_const).add (c2.matrix_mul continuous_const)
  have c6 : Continuous (fun x : Matrix (Fin (r + d)) (Fin (r + c)) F =>
      bDA x * B + bDD x * (m : Matrix (Fin c) (Fin c) F)) :=
    (c3.matrix_mul continuous_const).add (c4.matrix_mul continuous_const)
  exact (c1.measurable (measurableSet_Jset hLF r)).inter
    ((c3.measurable (measurableSet_IIset hLF d r)).inter
    ((c2.measurable (hI r c)).inter ((c4.measurable (hI d c)).inter
    ((c5.measurable (hI r c)).inter (c6.measurable (hI d c))))))
end GlobalTheory.CompanionTheory.QL.PsiVolume
