-- Prove2me | solution 1 for GlobalTheory.NoSec.gen_of_sec_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:06:42.896512+00:00
-- url     : https://prove2.me/submissions/d8dfeb59-8bfc-4fbc-a8b5-2df4b86a7be2

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_5c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_TranslateDivAdditive
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_30.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SectionsTranslationDifferenceEqZero
import Theorems.hex_c1.hex_9f.Thm_GlobalTheory_NoSec_isUnit_gs
import Theorems.hex_dd.hex_8c.Thm_GlobalTheory_NoSec_exists_global
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.KerPow
open GlobalTheory GlobalTheory.NoSec
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.NoSec
theorem _root_.solution [IsIntegral X] (hX : IsField Γ(X, ⊤)) {M : LB X} (hM : M.IsLB) (ν : X ⟶ X)
    (hν : Function.Surjective ν) (H : HasGen M (K := Fin 2) ![𝟙 X, ν] ![1, 1]) (σ : LB.Sec M) (i : M.ι)
    (hi : σ.f i ≠ 0) : ∃ t : LB.Gen M, t.IsGen := by
  obtain ⟨F, hF⟩ := exists_global hM ν H σ
  have hD : (X.basicOpen (σ.f i) : Set X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    exact hi ((basicOpen_eq_bot_iff _).1 (TopologicalSpace.Opens.ext h))
  have hD' : ((ν ⁻¹ᵁ X.basicOpen (σ.f i) : X.Opens) : Set X).Nonempty := by
    obtain ⟨y, hy⟩ := hD
    obtain ⟨z, rfl⟩ := hν y
    exact ⟨z, hy⟩
  obtain ⟨y, hy, hy'⟩ := nonempty_preirreducible_inter (X.basicOpen (σ.f i)).isOpen
    (ν ⁻¹ᵁ X.basicOpen (σ.f i)).isOpen hD hD'
  have hF0 : F ≠ 0 := by
    rintro rfl
    obtain ⟨u, hu⟩ := hF y i i (X.basicOpen_le _ hy) (X.basicOpen_le _ hy')
    have h1 := ((isUnit_gs (𝟙 X) y (σ.f i) hy).mul (isUnit_gs (𝟙 X ≫ ν) y (σ.f i) hy')).mul u.isUnit
    rw [← hu, gs_eq (𝟙 X) y ⊤ trivial, map_zero, map_zero] at h1
    exact not_isUnit_zero h1
  have hFu : IsUnit F := by
    obtain ⟨G, hG⟩ := hX.mul_inv_cancel hF0
    exact IsUnit.of_mul_eq_one G hG
  have hu : ∀ k, IsUnit (σ.f k) := fun k => X.toRingedSpace.isUnit_of_isUnit_germ _ _ fun z hz => by
    obtain ⟨j, hj⟩ := exists_chart hM (ν z)
    obtain ⟨u, hu⟩ := hF z k j hz hj
    have h1 : IsUnit (gs (𝟙 X) z ⊤ F) := by
      rw [gs_eq (𝟙 X) z ⊤ trivial]
      exact (hFu.map _).map _
    rw [hu] at h1
    have h2 := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h1)
    exact (congrArg IsUnit (gs_eq (𝟙 X) z (M.U k) hz _)).mp h2
  exact ⟨⟨fun j => (hu j).unit⟩, fun i j => Units.ext (σ.compat i j)⟩
end GlobalTheory.NoSec
