-- Prove2me | solution 1 for GlobalTheory.ExtLB.exists_eq_of_traits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:58:37.815589+00:00
-- url     : https://prove2.me/submissions/8cabe522-1e53-437d-b09d-5ed809000824

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_74.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormal
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_06.hex_d0.Thm_GlobalTheory_exists_algebraMap_eq_of_forall_discreteValuationSubring
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ExtLB
open IsLocalRing
variable {X : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
variable {L : LB X}
namespace GlobalTheory.ExtLB
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [CharZero R] (q : FractionRing R)
    (H : ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ∀ (φ : R →+* W)
      (gam : FractionRing R →+* FractionRing W), (∀ r, gam (algebraMap R _ r) = algebraMap W _ (φ r)) →
      ∃ w : W, gam q = algebraMap W _ w) : ∃ r : R, algebraMap R _ r = q := by
  refine exists_algebraMap_eq_of_forall_discreteValuationSubring fun V hV h1 _ => ?_
  let W := AdicCompletion (maximalIdeal V) V
  have inj : Function.Injective ((algebraMap W (FractionRing W)).comp (algebraMap V W)) :=
    (IsFractionRing.injective W _).comp (algebraMap_adicCompletion_injective_of_dvr V)
  let φ : R →+* W := (algebraMap V W).comp ((algebraMap R (FractionRing R)).codRestrict V h1)
  let gam : FractionRing R →+* FractionRing W := IsFractionRing.lift (A := V) inj
  have hg : ∀ v : V, gam v = algebraMap W _ (algebraMap V W v) := fun v => IsFractionRing.lift_algebraMap inj v
  have hφ : Function.Injective φ := (algebraMap_adicCompletion_injective_of_dvr V).comp
    fun a b hab => IsFractionRing.injective R (FractionRing R) (congrArg Subtype.val hab)
  obtain ⟨w, hw⟩ := H W ⟨inferInstance, inferInstance, charZero_of_injective_ringHom hφ⟩ φ gam
    (fun r => hg ⟨_, h1 r⟩)
  by_contra hq
  have hq0 : q ≠ 0 := fun h => hq (h ▸ V.zero_mem)
  have hi : q⁻¹ ∈ V := (V.mem_or_inv_mem q).resolve_left hq
  have hu : IsUnit (algebraMap V W ⟨_, hi⟩) := IsUnit.of_mul_eq_one w (IsFractionRing.injective W (FractionRing W) (by
    rw [map_mul, ← hg, ← hw, ← map_mul, map_one]
    exact (congrArg gam (inv_mul_cancel₀ hq0)).trans (map_one _)))
  obtain ⟨b, hb⟩ := ((isUnit_map_iff (algebraMap V W) _).1 hu).exists_right_inv
  have : q⁻¹ * b = 1 := congrArg Subtype.val hb
  have e : (b : FractionRing R) = q := by rw [eq_inv_of_mul_eq_one_right this, inv_inv]
  exact hq (e ▸ b.2)
end GlobalTheory.ExtLB
