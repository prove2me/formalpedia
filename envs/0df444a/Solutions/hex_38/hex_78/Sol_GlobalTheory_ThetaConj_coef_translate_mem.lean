-- Prove2me | solution 1 for GlobalTheory.ThetaConj.coef_translate_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:28:39.805647+00:00
-- url     : https://prove2.me/submissions/ba78bf3f-6266-4c4d-a1af-b594279c4c8c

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
import Theorems.hex_b4.hex_53.Thm_GlobalTheory_ThetaConj_lamConj_eq_self
import Theorems.hex_e5.hex_ef.Thm_GlobalTheory_ThetaConj_isLat_lamOf
import Theorems.hex_07.hex_50.Thm_GlobalTheory_GaloisDescent_complex_mem_range_of_forall_algEquiv
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_fd.hex_a9.Thm_GlobalTheory_T_admJ_and_torsion_data_algebraic
import Theorems.hex_3e.hex_8c.Thm_GlobalTheory_T_galois_conj_taylor_thetaTranslate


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
theorem _root_.solution {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (h : Crv D cc δ) {x : ℂ}
    (hx : InRationalLattice (lamOf D cc δ) x) (n : ℕ) :
    coef1 (U1 (lamOf D cc δ) x (sgStar (lamOf D cc δ))) n ∈ TaylorLogMetric.Qbar := by
  obtain ⟨⟨-, hg2, hg3⟩, htor⟩ := (GlobalTheory.T.admJ_and_torsion_data_algebraic D (GlobalTheory.InducedType.induced_type D).1).2 cc δ h
  obtain ⟨m, hm, hmx⟩ := hx
  obtain ⟨y, hy⟩ := GlobalTheory.GaloisDescent.complex_mem_range_of_forall_algEquiv (K := TaylorLogMetric.Qbar)
    (coef1 (U1 (lamOf D cc δ) x (sgStar (lamOf D cc δ))) n) (fun σ => by
      have hσ : ∀ z ∈ TaylorLogMetric.Qbar, cj ⊤ (topHom (σ : ℂ →+* ℂ)) z = z := fun z hz => by
        rw [cj_top]; exact σ.commutes ⟨z, hz⟩
      have hK : FixK D ⊤ (topHom (σ : ℂ →+* ℂ)) := fun a => ⟨IntermediateField.mem_top, hσ _ (by
        rw [mem_algebraicClosure_iff]
        exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (a : D.host.E)).algHom D.host.φ₀.toRatAlgHom)⟩
      have hL := lamConj_eq_self (isLat_lamOf h) (hσ _ hg2) (hσ _ hg3)
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      have hg := GlobalTheory.T.galois_conj_taylor_thetaTranslate D cc δ h ⊤ _ hK IntermediateField.mem_top IntermediateField.mem_top x x (2 * m)
        (by omega) (by convert hmx using 1; push_cast; ring) (by
          unfold Adp1 StarPt
          rw [hL]
          by_cases hin : x / ((2 * (2 * m) : ℕ) : ℂ) ∈ lamOf D cc δ
          · exact Or.inl ⟨hin, hin⟩
          · obtain ⟨h1, h2⟩ := htor _ ⟨m * (2 * (2 * m)), by positivity, by
              convert hmx using 1; push_cast; field_simp⟩ hin
            exact Or.inr ⟨hin, hin, IntermediateField.mem_top, IntermediateField.mem_top, (hσ _ h1).symm,
              (hσ _ h2).symm⟩) (fun _ => IntermediateField.mem_top) n
      rw [hL, cj_top] at hg
      exact hg)
  rw [← hy]
  exact y.2
end GlobalTheory.ThetaConj
