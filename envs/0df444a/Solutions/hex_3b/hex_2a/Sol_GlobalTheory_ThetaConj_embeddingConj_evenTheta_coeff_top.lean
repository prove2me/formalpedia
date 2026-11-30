-- Prove2me | solution 1 for GlobalTheory.ThetaConj.embeddingConj_evenTheta_coeff_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:38:18.533063+00:00
-- url     : https://prove2.me/submissions/bf8ac8f9-d9b4-44a3-a021-f61186a45c8c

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
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_85.hex_92.Thm_GlobalTheory_ThetaConj_conj_conj_lat
import Theorems.hex_20.hex_80.Thm_GlobalTheory_ThetaConj_evenTheta_conjugateLattice
import Theorems.hex_6e.hex_b2.Thm_GlobalTheory_ThetaConj_taylorCoeff_complexConj_conjugate
import Theorems.hex_7c.hex_cf.Thm_GlobalTheory_ThetaConj_twoTorsionCMPoint_complexConj
import Theorems.hex_e5.hex_ef.Thm_GlobalTheory_ThetaConj_isLat_lamOf
import Theorems.hex_60.hex_e7.Thm_GlobalTheory_ThetaConj_embeddingConj_evenTheta_coeff_of_fixes_field
import Theorems.hex_76.hex_82.Thm_GlobalTheory_ThetaConj_cj_rhoBar
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_e2.Thm_GlobalTheory_T_cmTheta_complexConjugation_compatible
import Theorems.hex_ac.hex_f4.Thm_GlobalTheory_T_conjugate_curveDatum_lattice_isCurveLattice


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
theorem _root_.solution {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (h : Crv D cc δ)
    (ρ : (⊤ : IntermediateField ℚ ℂ) →ₐ[ℚ] ℂ) {t t' : ℂ}
    (ht : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t) (ht' : GL3Theta.IsTwoTorsionPointUnkilled D (lamConj ⊤ ρ (lamOf D cc δ)) t') (n : ℕ) :
    cj ⊤ ρ (coef1 (GL3Theta.th0 (lamOf D cc δ) t) n) = coef1 (GL3Theta.th0 (lamConj ⊤ ρ (lamOf D cc δ)) t') n := by
  obtain ⟨hK, hT, -⟩ := GlobalTheory.T.cmTheta_complexConjugation_compatible D cc δ h ⊤ ρ
    ⟨fun _ _ => IntermediateField.mem_top, IntermediateField.mem_top, IntermediateField.mem_top⟩
  rcases hK with hK | hK
  · exact embeddingConj_evenTheta_coeff_of_fixes_field h ρ hK ht ht' n
  · have hL : lamConj ⊤ (rhoBar ⊤ ρ) (lamOf D cc δ) =
        (lamConj ⊤ ρ (lamOf D cc δ)).map (starRingEnd ℂ).toAddMonoidHom := congrArg Tor.abelian₂ hT
    obtain ⟨cc', δ', h', -, hL'⟩ :=
      GlobalTheory.T.conjugate_curveDatum_lattice_isCurveLattice D cc δ h ⊤ _ hK IntermediateField.mem_top IntermediateField.mem_top 1 one_pos
    have hlat : IsLat (lamConj ⊤ ρ (lamOf D cc δ)) := by
      rw [← conj_conj_lat (lamConj ⊤ ρ (lamOf D cc δ)), ← hL, hL']
      exact (isLat_lamOf h').conj
    have key := embeddingConj_evenTheta_coeff_of_fixes_field h _ hK (t' := starRingEnd ℂ t') ht (hL ▸ twoTorsionCMPoint_complexConj ht') n
    rw [hL, evenTheta_conjugateLattice hlat, taylorCoeff_complexConj_conjugate, cj_rhoBar] at key
    exact (starRingEnd ℂ).injective key
end GlobalTheory.ThetaConj
