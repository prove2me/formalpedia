-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhittakerGL2Bound.pS_comp_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:04:37.74089+00:00
-- url     : https://prove2.me/submissions/41e73873-5e5e-4806-9c90-9a1bfc16fedf

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Definitions.hex_df.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeminormCompUnitaryLe
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
import Definitions.hex_5b.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPow
import Definitions.hex_bf.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl2ComplexIwasawaDecomposition
import Definitions.hex_38.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteBoundComplex
import Definitions.hex_d3.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL2BoundComplex
import Theorems.hex_f7.hex_f9.Thm_GlobalTheory_CompanionTheory_WhittakerGL2Bound_pS_le_Pn
import Theorems.hex_cb.hex_eb.Thm_GlobalTheory_CompanionTheory_GodementFE_Unif_sup_le_pS
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_6d.hex_78.Thm_GroundTheory_LocalField_IsUnramified_sup
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerGL2Bound
open GlobalTheory.CompanionTheory.GodementFE.Unif
namespace GlobalTheory.CompanionTheory.WhittakerGL2Bound
theorem _root_.solution (N : ℕ) (T : Sp →L[ℝ] Sp) :
    ∃ (N' : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ f : Sp, pS N (T f) ≤ D * pS N' f := by
  have hc : Continuous (Pn N) := Seminorm.continuous_finsetSup fun i _ =>
    (schwartz_withSeminorms ℝ (Fin 2 → ℂ) ℂ).continuous_seminorm i
  let q : Seminorm ℝ Sp := (Pn N).comp T.toLinearMap
  have hq : Continuous q := hc.comp T.continuous
  obtain ⟨u, C, -, hle⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (Fin 2 → ℂ) ℂ) q hq
  have hN : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by positivity
  refine ⟨u.sup fun i => max i.1 i.2, ((N : ℝ) + 1) ^ 2 * C, mul_nonneg hN C.2, fun f => ?_⟩
  have h1 : q f ≤ (C : ℝ) * (u.sup (schwartzSeminormFamily ℝ (Fin 2 → ℂ) ℂ)) f := hle f
  have h2 : (u.sup (schwartzSeminormFamily ℝ (Fin 2 → ℂ) ℂ)) f ≤
      pS (u.sup fun i => max i.1 i.2) f := by
    refine sup_le_pS u (fun i hi => ?_) f
    have := Finset.le_sup (f := fun i : ℕ × ℕ => max i.1 i.2) hi
    exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
  calc pS N (T f) ≤ ((N : ℝ) + 1) ^ 2 * q f := pS_le_Pn N (T f)
    _ ≤ ((N : ℝ) + 1) ^ 2 * ((C : ℝ) * pS (u.sup fun i => max i.1 i.2) f) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 C.2)) hN
    _ = _ := by ring
end GlobalTheory.CompanionTheory.WhittakerGL2Bound
