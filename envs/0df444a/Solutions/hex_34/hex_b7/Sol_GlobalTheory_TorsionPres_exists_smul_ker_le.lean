-- Prove2me | solution 1 for GlobalTheory.TorsionPres.exists_smul_ker_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:09:37.308472+00:00
-- url     : https://prove2.me/submissions/179acb4a-10ca-4dbf-b765-398a3cdea6fe

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_bd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NilpotentCoordinates
import Definitions.hex_b3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowEqScaleAndExistsUniqueTorsion
import Definitions.hex_03.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionLocalPresentationSmoothGroup
import Theorems.hex_35.hex_80.Thm_GlobalTheory_NilCoord_ext_of_nil
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.AbLaw
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.TorsionPres
variable {O : Type} [CommRing O] [IsLocalRing O] {B : Type} [CommRing B] [Algebra O B]
variable {g : ℕ}
namespace GlobalTheory.TorsionPres
theorem _root_.solution (π : MvPolynomial (Fin g) O →ₐ[O] B) (hπ : π.toRingHom.Etale)
    (e : B →ₐ[O] O) :
    ∃ r : B, e r = 1 ∧ ∀ b, e b = 0 → r * b ∈ Ideal.span (Set.range fun i =>
      π (MvPolynomial.X i) - algebraMap O B (e (π (MvPolynomial.X i)))) := by
  set J : Ideal B := Ideal.span (Set.range fun i =>
      π (MvPolynomial.X i) - algebraMap O B (e (π (MvPolynomial.X i)))) with hJ
  set I : Ideal B := RingHom.ker e with hI
  have hsub : ∀ b, b - algebraMap O B (e b) ∈ I := fun b => by
    simp [hI, RingHom.mem_ker]
  have h1 : Ideal.Quotient.mkₐ O (J ⊔ I * I) =
      (Ideal.Quotient.mkₐ O (J ⊔ I * I)).comp ((Algebra.ofId O B).comp e) := by
    refine GlobalTheory.NilCoord.ext_of_nil π hπ _ _ (fun b => ⟨2, ?_⟩) (fun j => ?_)
    · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply]
      rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, pow_two]
      exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hsub b) (hsub b))
    · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply]
      rw [Ideal.Quotient.eq]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)
  have h2 : I ≤ J ⊔ I • I := by
    intro b hb
    have := AlgHom.congr_fun h1 b
    have hb' : e b = 0 := hb
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply, hb', map_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  have hfp : Algebra.FinitePresentation O B := by
    letI : Algebra (MvPolynomial (Fin g) O) B := π.toRingHom.toAlgebra
    haveI : Algebra.Etale (MvPolynomial (Fin g) O) B := hπ
    haveI : IsScalarTower O (MvPolynomial (Fin g) O) B :=
      IsScalarTower.of_algebraMap_eq fun r => (π.commutes r).symm
    exact Algebra.FinitePresentation.trans O (MvPolynomial (Fin g) O) B
  have hfg : I.FG := Algebra.FinitePresentation.ker_fG_of_surjective e
    (fun c => ⟨algebraMap O B c, by simp⟩)
  obtain ⟨r, hr1, hr2⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hfg le_rfl h2
  refine ⟨r, ?_, fun b hb => hr2 (Submodule.smul_mem_pointwise_smul b r I hb)⟩
  have : e (r - 1) = 0 := hr1
  rwa [map_sub, map_one, sub_eq_zero] at this
end GlobalTheory.TorsionPres
