-- Prove2me | solution 1 for GlobalTheory.ZEul.pInf_lastRow_tl_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:49:03.174898+00:00
-- url     : https://prove2.me/submissions/7770d463-28e0-4516-9e4c-f2b3f7ec3c88

import Mathlib
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTermZero
import Definitions.hex_56.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CellLintegral
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuous
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_d1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantProj
import Definitions.hex_68.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumRankinSelbergSchurTermFinsuppEulerProductStatement
import Definitions.hex_62.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhitMulLocGLDiagPowOfFixed
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_10.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicDiagonalUniformizerEqProdLocalDiagonalStatement
import Definitions.hex_77.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDiagonalUniformizerEqZeroOfNotAntitoneStatement
import Definitions.hex_12.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MirabolicCellDecompositionLastRowStatement
import Definitions.hex_b9.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LastRowCongruenceIndicatorDiagonalUniformizerMulStatement
import Definitions.hex_ea.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdelicAbsDetPowDiagonalUniformizerMulStatement
import Definitions.hex_9b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergLocalTermEqSphericalWhittakerProducStatement
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicDiagonalUniformizerCommuteOfOneOffStatement
import Definitions.hex_ab.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ShintaniUnfoldedIntegrandEvalTorusCell
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep Formalism.L2.Host Formalism.UG GlobalTheory.LFun
open scoped ENNReal ComplexConjugate nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ZEul
namespace GlobalTheory.ZEul
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (m : ℕ)
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ) (l : HeightOneSpectrum (𝓞 E) →₀ (Fin (m + 1) → ℤ))
    (g : GA E (m + 1)),
    (fun i => pInf E (GlobalTheory.ZEul.lastRow (GlobalTheory.CellDec.tl (m + 1) ϖ l * g) i)) = fun i => pInf E (GlobalTheory.ZEul.lastRow g i) := by
  intro E _ _ _ m ϖ l g
  funext i
  have h := congrArg (fun M : GL (Fin (m + 1)) (Cinf E) => (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (Cinf E)) (Fin.last m) i)
    (show Matrix.GeneralLinearGroup.map (pInf E) (GlobalTheory.CellDec.tl (m + 1) ϖ l * g) =
      Matrix.GeneralLinearGroup.map (pInf E) g by rw [map_mul, GlobalTheory.CellDec.tl, pInf_finGL, one_mul])
  exact h
end GlobalTheory.ZEul
