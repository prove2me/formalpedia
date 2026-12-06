-- Prove2me | solution 1 for GlobalTheory.TorsionModel.exists_ell_torsion_sections
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:17:07.865809+00:00
-- url     : https://prove2.me/submissions/da634bf4-9b0f-4dca-a97e-2c95f1bcaeb4

import Mathlib
import Definitions.hex_d2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPureBCId
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffCurveOver
import Definitions.hex_02.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmEllipticCurveIntegersWithPeriod
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomExtDvrOfCardTorsion
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_6e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmEllipticCurveGaloisTorsionSections
import Theorems.hex_af.hex_98.Thm_GlobalTheory_CM_exists_ellMap
import Theorems.hex_22.hex_f7.Thm_GlobalTheory_CurveField_ex_pow_eq_one
import Theorems.hex_d2.hex_a6.Thm_GlobalTheory_Ex_UnifModel_spMap_comp
import Theorems.hex_d0.hex_90.Thm_GlobalTheory_TorsionModel_exists_ell_fibre
import Theorems.hex_5d.hex_e1.Thm_GlobalTheory_TorsionModel_exists_integral_points
import Theorems.hex_3f.hex_eb.Thm_GlobalTheory_exists_mulEquiv_of_isGrpPullback
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PureLift
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.TorsionModel
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (n : ℕ), 0 < n → ∃ (N : IntermediateField ℚ ℂ) (_ : NumberField N) (_ : IsGalois ℚ N) (ω : 𝓞 N) (C : GlobalTheory.CM.Ell H (𝓞 N) ω) (C₀ : GlobalTheory.CompRat.Curve H) (ψ : C₀.P.A.left ⟶ C.P.A.left), (2 * ω - 1) ^ 2 = -(H.d : 𝓞 N) ∧ IsGrpPullback C₀.P.A C.P.A (spMap ((algebraMap N ℂ).comp (algebraMap (𝓞 N) N))) ψ ∧ ∀ a : ℤ × ℤ, ∃ y : Over.mk (𝟙 (Sp (𝓞 N))) ⟶ C.P.A, y ^ n = 1 ∧ C₀.pt (GlobalTheory.CompRat.wC H a / n) ≫ ψ = spMap ((algebraMap N ℂ).comp (algebraMap (𝓞 N) N)) ≫ y.left := by
  intro E _ _ _ H n hn
  obtain ⟨M, _, ω, C, C₀, ψ, hω, hψ⟩ := exists_ell_fibre H
  obtain ⟨N, _, _, f, hf, hN⟩ := exists_integral_points firstFiveLaws.1.mulN C.P
    ((algebraMap M ℂ).comp (algebraMap (𝓞 M) M)) hn
  obtain ⟨C', φ, -, ⟨-, hφ, -⟩, -⟩ := CM.exists_ellMap firstFiveLaws.1.polBaseChange E H _ ω C _ f
  have e : spMap ((algebraMap N ℂ).comp (algebraMap (𝓞 N) N)) ≫ spMap f =
      spMap ((algebraMap M ℂ).comp (algebraMap (𝓞 M) M)) := Ex.UnifModel.spMap_comp fun r => congr($hf r)
  have w : ψ ≫ C.P.A.hom = (C₀.P.A.hom ≫ spMap ((algebraMap N ℂ).comp (algebraMap (𝓞 N) N))) ≫ spMap f := by
    rw [Category.assoc, e, hψ.1.w]
  refine ⟨N, inferInstance, inferInstance, f ω, C', C₀, hφ.1.lift _ _ w, by simpa [map_ofNat] using congrArg f hω,
    hφ.cancel (hψ.congr e.symm (hφ.1.lift_fst _ _ w).symm) (hφ.1.lift_snd _ _ w), fun a => ?_⟩
  obtain ⟨ε, hε⟩ := exists_mulEquiv_of_isGrpPullback hψ (𝟙 (Sp ℂ)) _ (Category.id_comp _).symm
  obtain ⟨ε', hε'⟩ := exists_mulEquiv_of_isGrpPullback hφ (𝟙 (Sp (𝓞 N))) _ (Category.id_comp _).symm
  obtain ⟨y, hy, hy'⟩ := hN (ε (C₀.u.ex fun _ => C₀.c * (CompRat.wC H a / n))) (by
    rw [← map_pow]
    exact (congrArg ε (CurveField.ex_pow_eq_one C₀ hn a)).trans (map_one ε))
  obtain ⟨z, rfl⟩ := ε'.surjective y
  rw [hε, hε'] at hy'
  refine ⟨z, ε'.injective (by rw [map_pow, hy, map_one]), ?_⟩
  have ho : C₀.pt (CompRat.wC H a / n) ≫ C₀.P.A.hom = 𝟙 _ := Over.w (C₀.u.ex fun _ => C₀.c * (CompRat.wC H a / n))
  have hz : z.left ≫ C'.P.A.hom = 𝟙 (Sp (𝓞 N)) := Over.w z
  refine hφ.1.hom_ext ?_ ?_
  · rw [Category.assoc, hφ.1.lift_fst, Category.assoc]
    exact hy'.symm
  · rw [Category.assoc, hφ.1.lift_snd, Category.assoc, hz, reassoc_of% ho]
    exact (Category.comp_id _).symm
