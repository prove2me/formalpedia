-- Prove2me | solution 1 for UpperTheory.exists_affineBlowup_coordinate_chart_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:37:16.287522+00:00
-- url     : https://prove2.me/submissions/6b92de9a-8b5a-42dd-b31e-495a8fcce621

import Mathlib
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_bd.hex_b0.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsAffineBlowupCoordinateChartCover
import Theorems.hex_bb.hex_6d.Thm_FunctorialResolution_Blowup_affineBlowupChart_comp_toSpec
import Theorems.hex_3c.hex_58.Thm_FunctorialResolution_Blowup_algebraMap_chart_eq_chartRingHom
import Theorems.hex_bf.hex_14.Thm_FunctorialResolution_Blowup_chartFraction_eq_mk
import Theorems.hex_fa.hex_86.Thm_FunctorialResolution_Blowup_chartRingHom_coe_eq_chartFraction_mul
import Theorems.hex_62.hex_db.Thm_FunctorialResolution_Blowup_chartRingHom_mem_nonZeroDivisors
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_bb.hex_20.Thm_FunctorialResolution_Blowup_reesGenerator_mem_reesGrading
import Theorems.hex_a7.hex_06.Thm_FunctorialResolution_EmbeddedResolution_awayCoordGenEquivMvPolynomial_symm_comp_coordBlowupSubst
import Theorems.hex_ab.hex_7b.Thm_FunctorialResolution_EmbeddedResolution_iSup_opensRange_affineBlowupChart_coordIdealGen
import Theorems.hex_b2.hex_59.Thm_P2M_FunctorialResolution_Blowup_affineBlowupChart_eq_away__6f5d034cade6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply


section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open FunctorialResolution.Blowup FunctorialResolution.EmbeddedResolution
private theorem chart_preimage_opensRange {R : Type} [CommRing R] (I : Ideal R) (c a : ↥I) :
    affineBlowupChart I c ⁻¹ᵁ (affineBlowupChart I a).opensRange
      = PrimeSpectrum.basicOpen (chartFraction I c a) := by
  rw [opensRange_affineBlowupChart_eq_basicOpen, affineBlowupChart_eq_awayι]
  refine (Proj.awayι_preimage_basicOpen (reesGrading I) (reesGenerator_mem_reesGrading I c) Nat.one_pos
    (reesGenerator_mem_reesGrading I a) Nat.one_pos).trans ?_
  congr 1
  rw [chartFraction_eq_mk]
  apply HomogeneousLocalization.val_injective
  simp [HomogeneousLocalization.Away.mk]
private theorem equiv_symm_X {A : Type} [CommRing A] {D : ℕ} (j k : Fin D) (hkj : k ≠ j) :
    (awayCoordGenEquivMvPolynomial A (Finset.univ : Finset (Fin D)) j (Finset.mem_univ j)).symm
        (MvPolynomial.X k)
      = chartFraction (coordIdeal A (Finset.univ : Finset (Fin D)))
          (coordIdealGen A Finset.univ j (Finset.mem_univ j))
          (coordIdealGen A Finset.univ k (Finset.mem_univ k)) := by
  have hcomp := awayCoordGenEquivMvPolynomial_symm_comp_coordBlowupSubst A
    (Finset.univ : Finset (Fin D)) j (Finset.mem_univ j)
  have hk := RingHom.congr_fun hcomp (MvPolynomial.X k)
  have hj := RingHom.congr_fun hcomp (MvPolynomial.X j)
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.toRingHom_eq_coe] at hk hj
  rw [coordBlowupSubst_X_of_mem A _ j (Finset.mem_univ k) hkj, map_mul] at hk
  rw [coordBlowupSubst_X_self] at hj
  have h3 := chartRingHom_coe_eq_chartFraction_mul (coordIdeal A (Finset.univ : Finset (Fin D)))
    (coordIdealGen A Finset.univ j (Finset.mem_univ j)) (coordIdealGen A Finset.univ k (Finset.mem_univ k))
  have hnz := chartRingHom_mem_nonZeroDivisors (coordIdeal A (Finset.univ : Finset (Fin D)))
    (coordIdealGen A Finset.univ j (Finset.mem_univ j))
  rw [coe_coordIdealGen] at h3 hnz
  rw [coe_coordIdealGen] at h3
  rw [← hj] at hnz h3
  rw [← hk] at h3
  exact (mul_cancel_right_mem_nonZeroDivisors hnz).mp h3
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open FunctorialResolution.Blowup FunctorialResolution.EmbeddedResolution
namespace UpperTheory
theorem _root_.solution :
    ∀ (A : Type) [CommRing A] (D : ℕ),
        ∃ (c : Fin D → (Spec (CommRingCat.of (MvPolynomial (Fin D) A)) ⟶
            affineBlowup (coordIdeal A (Finset.univ : Finset (Fin D))))) (_ : ∀ j, IsOpenImmersion (c j)),
          (∀ j, c j ≫ AffineBlowup.toSpec (coordIdeal A (Finset.univ : Finset (Fin D))) =
            Spec.map (CommRingCat.ofHom (coordBlowupSubst A Finset.univ j).toRingHom)) ∧
          (⨆ j, (c j).opensRange = ⊤) ∧
          ∀ j k, c j ⁻¹ᵁ (c k).opensRange =
            PrimeSpectrum.basicOpen (if k = j then (1 : MvPolynomial (Fin D) A) else MvPolynomial.X k) := by
  intro A _ D
  classical
  let I := coordIdeal A (Finset.univ : Finset (Fin D))
  let e : ∀ j : Fin D, _ := fun j =>
    awayCoordGenEquivMvPolynomial A (Finset.univ : Finset (Fin D)) j (Finset.mem_univ j)
  refine ⟨fun j => Spec.map (e j).toCommRingCatIso.hom ≫
    affineBlowupChart I (coordIdealGen A Finset.univ j (Finset.mem_univ j)), fun j => inferInstance,
    ?_, ?_, ?_⟩
  · intro j
    rw [Category.assoc, affineBlowupChart_comp_toSpec, ← Spec.map_comp]
    congr 1
    ext x : 1
    have hcomp := awayCoordGenEquivMvPolynomial_symm_comp_coordBlowupSubst A
      (Finset.univ : Finset (Fin D)) j (Finset.mem_univ j)
    rw [algebraMap_chart_eq_chartRingHom, ← hcomp]
    simp [e]
  · apply top_unique
    rw [← iSup_opensRange_affineBlowupChart_coordIdealGen A (Finset.univ : Finset (Fin D))]
    refine iSup_le fun i => le_iSup_of_le i.1 ?_
    rw [Scheme.Hom.opensRange_comp_of_isIso]
  · intro j k
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.comp_preimage, chart_preimage_opensRange,
      SpecMap_preimage_basicOpen]
    split_ifs with hkj
    · subst hkj
      have h1 : chartFraction I (coordIdealGen A Finset.univ k (Finset.mem_univ k))
          (coordIdealGen A Finset.univ k (Finset.mem_univ k)) = 1 := by
        rw [chartFraction_eq_mk]
        apply HomogeneousLocalization.val_injective
        simp
      simp [h1]
      rfl
    · have h2 := equiv_symm_X (A := A) j k hkj
      rw [← h2]
      simp [e]
      rfl
end UpperTheory
