-- Prove2me | solution 1 for GlobalTheory.ThetaConj.cmTheta_taylorCoeff_algebraic_and_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:46:12.422429+00:00
-- url     : https://prove2.me/submissions/5d035f81-794e-42fa-b723-949d469ea3b3

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_fa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatibleStatement
import Definitions.hex_67.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLatticeStatement
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTaylorThetaTranslateStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Theorems.hex_d0.hex_7c.Thm_GlobalTheory_ThetaConj_cj_top
import Theorems.hex_96.hex_8e.Thm_GlobalTheory_ThetaConj_lamConj_congr
import Theorems.hex_42.hex_f8.Thm_GlobalTheory_ThetaConj_exists_ext
import Theorems.hex_38.hex_78.Thm_GlobalTheory_ThetaConj_coef_translate_mem
import Theorems.hex_5b.hex_86.Thm_GlobalTheory_ThetaConj_taylorCoeff_evenTheta_cmCurve_algebraic
import Theorems.hex_3b.hex_2a.Thm_GlobalTheory_ThetaConj_embeddingConj_evenTheta_coeff_top
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_fd.hex_a9.Thm_GlobalTheory_T_admJ_and_torsion_data_algebraic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaConj
namespace GlobalTheory.ThetaConj
theorem _root_.solution : ∀ D : D7, use1 D := by
  intro D cc δ h
  refine ⟨fun x hx n => coef_translate_mem h hx n, fun t ht n => taylorCoeff_evenTheta_cmCurve_algebraic h ht n, ?_⟩
  intro M ρ h2 h3 t t' ht ht' hM n
  obtain ⟨⟨-, hg2, hg3⟩, -⟩ := (GlobalTheory.T.admJ_and_torsion_data_algebraic D (GlobalTheory.InducedType.induced_type D).1).2 cc δ h
  obtain ⟨σ, hσ⟩ := exists_ext M ρ
  have hL : lamConj M ρ (lamOf D cc δ) = lamConj ⊤ (topHom σ) (lamOf D cc δ) :=
    lamConj_congr (by rw [cj_top]; exact hσ _ h2 hg2) (by rw [cj_top]; exact hσ _ h3 hg3)
  rw [hL] at ht' ⊢
  rw [hσ _ (hM n) (taylorCoeff_evenTheta_cmCurve_algebraic h ht n), ← cj_top]
  exact embeddingConj_evenTheta_coeff_top h _ ht ht' n
end GlobalTheory.ThetaConj
