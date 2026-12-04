-- Prove2me | solution 1 for GlobalTheory.TorsionLift.exists_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:00:32.271492+00:00
-- url     : https://prove2.me/submissions/d9544365-ced6-429a-9160-b479f6820009

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_7c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionGeometricPointOfField
import Definitions.hex_cc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OverPointsExtOfInjective
import Definitions.hex_42.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinsetPointExtendsValuationSubalgebra
import Definitions.hex_0d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartImageEqOneIffTorusPoint
import Definitions.hex_b1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartImageOneMulInv
import Definitions.hex_51.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLiftExtending
import Definitions.hex_9d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFormalTorusPointsSemiAbelianModel
import Definitions.hex_c3.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionLiftAbelianPartFiniteExtension
import Theorems.hex_d7.hex_54.Thm_GlobalTheory_TorsionLift_exists_char_root
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_ed.hex_f9.Thm_GlobalTheory_exists_complete_dvr_finite_subalgebra
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.UU.mem_kSubgroup



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TorsionLift
namespace GlobalTheory.TorsionLift
theorem _root_.solution (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [CharZero V] (F : Type) [Field F] [IsAlgClosed F] [Algebra V F]
    [FaithfulSMul V F] [Algebra.IsAlgebraic V F] (W₁ : Subalgebra V F) [Module.Finite V W₁] (N : ℕ) (hN : 1 ≤ N)
    {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {J : Type} [Finite J]
    (c : J → (Multiplicative X →* (W₁)ˣ)) :
    ∃ (W : Subalgebra V F) (_ : IsLocalRing W) (h : W₁ ≤ W),
      IsAdicComplete ((IsLocalRing.maximalIdeal V).map (algebraMap V W)) W ∧ IsLocalHom (algebraMap V W) ∧
      (∀ z : F, z ^ N = 1 → z ∈ W) ∧
      ∀ j, ∃ d : Multiplicative X →* (W)ˣ,
        d ^ N = (Units.map (Subalgebra.inclusion h).toRingHom.toMonoidHom).comp (c j) := by
  classical
  let β := Module.Free.chooseBasis ℤ X
  have hz : ∀ j i, ∃ z : F, z ^ N = ((c j (Multiplicative.ofAdd (β i))).val : F) :=
    fun j i => IsAlgClosed.exists_pow_nat_eq _ hN
  choose z hz using hz
  obtain ⟨g, hg⟩ := (Module.Finite.fg_top (R := V) (M := W₁))
  have := Fintype.ofFinite J
  let s : Finset F := (g.image Subtype.val ∪ Polynomial.nthRootsFinset N 1) ∪
    (Finset.univ.image fun p : J × Module.Free.ChooseBasisIndex ℤ X => z p.1 p.2)
  obtain ⟨W, hW, -, hc, -, -, hl, -, hint⟩ := GlobalTheory.exists_complete_dvr_finite_subalgebra V F s
  have hI : ∀ w : W₁, IsIntegral V (w : F) := fun w =>
    (Algebra.IsIntegral.isIntegral (R := V) w).map W₁.val
  have hle : W₁ ≤ W := by
    intro w hw
    have : (⟨w, hw⟩ : W₁) ∈ Submodule.span V (g : Set W₁) := hg ▸ Submodule.mem_top
    have h2 : Submodule.span V (g : Set W₁) ≤ (Subalgebra.toSubmodule W).comap W₁.val.toLinearMap := by
      rw [Submodule.span_le]
      intro a ha
      exact hint a (by simp only [s, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inl ⟨a, ha, rfl⟩)) (hI a)
    exact h2 this
  refine ⟨W, inferInstance, hle, hc, hl, ?_, fun j => exists_char_root β N _ fun i => ?_⟩
  · intro x hx
    refine hint x ?_ (IsIntegral.of_pow hN (by rw [hx]; exact isIntegral_one))
    simp only [s, Finset.mem_union]
    exact Or.inl (Or.inr ((Polynomial.mem_nthRootsFinset hN 1).2 hx))
  · have hm : z j i ∈ W := by
      refine hint _ ?_ (IsIntegral.of_pow hN (by rw [hz]; exact hI _))
      simp only [s, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨(j, i), Finset.mem_univ _, rfl⟩
    have he : (⟨z j i, hm⟩ : W) ^ N =
        (((Units.map (Subalgebra.inclusion hle).toRingHom.toMonoidHom).comp (c j)) (Multiplicative.ofAdd (β i))).val :=
      Subtype.ext (hz j i)
    have hu : IsUnit (⟨z j i, hm⟩ : W) := by
      rw [← isUnit_pow_iff (n := N) (by omega), he]; exact Units.isUnit _
    refine ⟨hu.unit, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, hu.unit_spec, he]
end GlobalTheory.TorsionLift
