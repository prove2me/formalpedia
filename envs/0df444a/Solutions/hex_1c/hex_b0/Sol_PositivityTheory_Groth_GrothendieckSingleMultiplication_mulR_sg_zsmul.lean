-- Prove2me | solution 1 for PositivityTheory.Groth.GrothendieckSingleMultiplication.mulR_sg_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T04:37:53.349853+00:00
-- url     : https://prove2.me/submissions/0f0f3dde-7af2-4631-8afa-fcdb85420ac8

import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_32.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalSegmentsReverseOrderedStatement
import Definitions.hex_6d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCanonicalSegmentOrderStatement
import Definitions.hex_30.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductPermEquivStatement
import Definitions.hex_e6.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalProductEquivMultiplicityOneStatement
import Definitions.hex_5c.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosStatement
import Definitions.hex_fb.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOfEquivStatement
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_18.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JhMultMulLeOfSteps
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_c1.hex_bd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_MultOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open PositivityTheory.Groth.GrothendieckSingleMultiplication
theorem solution (a : IrrGL k) (n : ℤ) (b : GrothGL k) : mulR (sg a) (n • b) = n • mulR (sg a) b := by
  have hleft : ∀ x : GrothGL k, mulR (sg a) x = x.sum fun y m => m • cl0 (prod₂ (IrrGL.rep a) (IrrGL.rep y)) := fun x => by
    simp [mulR, sg, Finsupp.sum_single_index]
  have hadd : ∀ b₁ b₂ : GrothGL k, mulR (sg a) (b₁ + b₂) = mulR (sg a) b₁ + mulR (sg a) b₂ := fun b₁ b₂ => by
    rw [hleft, hleft, hleft]
    exact Finsupp.sum_add_index' (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _)
  induction b using Finsupp.induction_linear with
  | zero => simp [mulR, sg]
  | add b₁ b₂ hb₁ hb₂ => rw [smul_add, hadd, hadd, smul_add, hb₁, hb₂]
  | single y m =>
    have hsm : n • Finsupp.single y m = Finsupp.single y (n * m) := by
      ext z; by_cases hz : z = y <;> simp [hz]
    rw [hsm, hleft, hleft, Finsupp.sum_single_index, Finsupp.sum_single_index, mul_smul]
    · simp
    · simp
