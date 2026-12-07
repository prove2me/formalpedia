-- Prove2me | solution 1 for GlobalTheory.HSShort.DetTop.linSubst_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T19:07:16.090793+00:00
-- url     : https://prove2.me/submissions/f797ab29-9c7d-44d6-a4a9-72ebf75b6d52

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_0b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfFrameNormEqZero
import Definitions.hex_9d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffDetMemSpanDetIntegralPolynomialVectorsStatement
import Definitions.hex_9c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHeightSubMeanLeDegreeFullLatticeDetIdealStatement
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HadamardIneqComplexCombinationsBasisStatement
import Definitions.hex_bb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDegreeGeHeightPolynomialVectorsDet
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
noncomputable section
open MeasureTheory
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.DetTop
namespace GlobalTheory.HSShort.DetTop
theorem _root_.solution {F : Type} [Field F] {B N n d : ℕ} (w : Matrix (Fin N) (Fin n) F)
    (P : Matrix (Fin d) (Fin d) (MvPolynomial (Fin B × Fin N) F)) :
    linSubst w P.det = (P.map (linSubst w)).det := by
  have := RingHom.map_det (aeval (fun p : Fin B × Fin N => ∑ k, C (w p.2 k) * X (p.1, k)) :
    MvPolynomial (Fin B × Fin N) F →ₐ[F] MvPolynomial (Fin B × Fin n) F).toRingHom P
  exact this
end GlobalTheory.HSShort.DetTop
