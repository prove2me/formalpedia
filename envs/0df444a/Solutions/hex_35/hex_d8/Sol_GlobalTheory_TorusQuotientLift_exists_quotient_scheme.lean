-- Prove2me | solution 1 for GlobalTheory.TorusQuotientLift.exists_quotient_scheme
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:31:34.291765+00:00
-- url     : https://prove2.me/submissions/0013c527-fc26-4167-8652-fa1eb71b0270

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_d9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfIsAffinePullbackQuotientOfIsNilpotent
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_70.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableOfSurjective
import Definitions.hex_af.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfRingMaps
import Definitions.hex_64.hex_66.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KerAppEqMapAppLEOfIsPullback
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusQuotientSchemeOverNilpotentThickening
import Theorems.hex_cf.hex_71.Thm_GlobalTheory_TorusQuotientLift_exists_quotient
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_TorusQuotientLift_Graded_exists_lift
import Theorems.hex_2c.hex_d0.Thm_GlobalTheory_TorusQuotientLift_Graded_mem_map
import Theorems.hex_a4.hex_39.Thm_GlobalTheory_TorusQuotientLift_Graded_isLocalization
import Theorems.hex_aa.hex_78.Thm_GlobalTheory_TorusQuotientLift_isWt_appLE_of_invariant
import Theorems.hex_2f.hex_a2.Thm_GlobalTheory_TorusQuotientLift_act_comp_q
import Theorems.hex_13.hex_7a.Thm_GlobalTheory_TorusQuotientLift_isWt_appLE_of_isGrpPullback
import Theorems.hex_85.hex_69.Thm_GlobalTheory_TorusQuotientLift_unitWts_mono
import Theorems.hex_9e.hex_42.Thm_GlobalTheory_TorusQuotientLift_exists_units_hom
import Theorems.hex_8c.hex_ef.Thm_GlobalTheory_TorusQuotientLift_exists_affine_unitWts
import Theorems.hex_aa.hex_d9.Thm_GlobalTheory_TorusQuotientLift_surjective_and_ker
import Theorems.hex_f5.hex_ad.Thm_GlobalTheory_TorusQuotientLift_isAffineOpen_of_preimage
import Theorems.hex_78.hex_88.Thm_GlobalTheory_AffineThickening_Lifts_preimage_basicOpen
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_d1.hex_20.Thm_GlobalTheory_UU_surjective_red
import Theorems.hex_ba.hex_23.Thm_GlobalTheory_UU_torus_stable_of_red
import Theorems.hex_ac.hex_58.Thm_GlobalTheory_functions_graded_by_weights
import Theorems.hex_10.hex_ce.Thm_GlobalTheory_invariant_functions_descend
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory.UU GlobalTheory.AffineThickening
noncomputable section
open GlobalTheory GlobalTheory.TorusQuotientLift
open MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TorusQuotientLift
theorem _root_.solution : (∀ (A : Type) [CommRing A] (J : Ideal A), IsNilpotent J → ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : Over (Spec (CommRingCat.of A))) [GrpObj G] [IsCommMonObj G] (G₀ : Over (Spec (CommRingCat.of (A ⧸ J)))) [GrpObj G₀] (F : G₀.left ⟶ G.left), IsGrpPullback G₀ G (red J) F → ∀ (Q₀ : TQ G₀ X) (i : splitTorus _ X ⟶ G), IsMonHom i → TorusCompat (red J) F Q₀.i i → ∃ (B : Over (Spec (CommRingCat.of A))) (q : G ⟶ B) (j : Q₀.B.left ⟶ B.left), IsPullback j Q₀.B.hom B.hom (red J) ∧ Q₀.q.left ≫ j = F ≫ q.left ∧ IsAffineHom q.left ∧ ∀ b : B.left, ∃ V : B.left.Opens, b ∈ V ∧ IsAffineOpen V ∧ (∀ a : Γ(G.left, q.left ⁻¹ᵁ V), IsWt i _ a 0 ↔ ∃ c, (q.left.app V).hom c = a) ∧ Function.Injective (q.left.app V).hom ∧ (snd (splitTorus _ X) G).left ⁻¹ᵁ (q.left ⁻¹ᵁ V) ≤ ((fst (splitTorus _ X) G ≫ i) * snd _ G).left ⁻¹ᵁ (q.left ⁻¹ᵁ V) ∧ ∃ u : Multiplicative X →* Γ(G.left, q.left ⁻¹ᵁ V)ˣ, ∀ χ, IsWt i _ (u (Multiplicative.ofAdd χ)).val χ) := by
  intro A _ J hJ X _ _ _ G _ _ G₀ _ F hF Q₀ i hi hT
  have : IsClosedImmersion F := MorphismProperty.of_isPullback hF.1.flip inferInstance
  have : Surjective F := MorphismProperty.of_isPullback hF.1.flip (surjective_red hJ)
  have := Q₀.q_affine
  have hd := invariant_functions_descend _ G₀ Q₀.B _ Q₀.q Q₀.i Q₀.q_hom Q₀.i_hom Q₀.q_flat Q₀.q_surj inferInstance
    Q₀.isKernel
  have st₀ : ∀ U : Q₀.B.left.Opens, (snd (splitTorus _ X) G₀).left ⁻¹ᵁ (Q₀.q.left ⁻¹ᵁ U) ≤
      ((fst (splitTorus _ X) G₀ ≫ Q₀.i) * snd _ G₀).left ⁻¹ᵁ (Q₀.q.left ⁻¹ᵁ U) := fun U => by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← Over.comp_left, ← Over.comp_left, act_comp_q]
  have st : ∀ (U : Q₀.B.left.Opens) (V : G.left.Opens), F ⁻¹ᵁ V = Q₀.q.left ⁻¹ᵁ U →
      (snd (splitTorus _ X) G).left ⁻¹ᵁ V ≤ ((fst (splitTorus _ X) G ≫ i) * snd _ G).left ⁻¹ᵁ V := fun U V e =>
    torus_stable_of_red A J hJ X G G₀ F hF Q₀.i i hT V (e ▸ st₀ U)
  have aff : ∀ (U : Q₀.B.left.Opens), IsAffineOpen U → ∀ V : G.left.Opens, F ⁻¹ᵁ V = Q₀.q.left ⁻¹ᵁ U →
      IsAffineOpen V := fun U hU V e => isAffineOpen_of_preimage hJ hF.1 (e ▸ hU.preimage Q₀.q.left)
  have gr : ∀ (U : Q₀.B.left.Opens), IsAffineOpen U → ∀ V : G.left.Opens, F ⁻¹ᵁ V = Q₀.q.left ⁻¹ᵁ U →
      Graded i V := fun U hU V e => functions_graded_by_weights _ G X i hi V (aff U hU V e) (st U V e)
  have lft : ∀ (U : Q₀.B.left.Opens), IsAffineOpen U → ∀ (V : G.left.Opens) (e : F ⁻¹ᵁ V = Q₀.q.left ⁻¹ᵁ U) (χ : X)
      (y : Γ(G₀.left, Q₀.q.left ⁻¹ᵁ U)), IsWt Q₀.i _ y χ → ∃ x, IsWt i V x χ ∧ (F.appLE V _ e.ge).hom x = y := by
    intro U hU V e χ y hy
    obtain ⟨u, rfl⟩ := (surjective_and_ker hF.1 (aff U hU V e) e).1 y
    exact (gr U hU V e).exists_lift (functions_graded_by_weights _ G₀ X Q₀.i Q₀.i_hom _ (hU.preimage _) (st₀ U)) _
      (isWt_appLE_of_isGrpPullback hF hT e.ge) u hy
  obtain ⟨B, s, q, j, hqs, hj, hsq, H⟩ := exists_quotient hJ G.hom F Q₀.B.hom Q₀.q.left
    (by rw [hF.1.w, ← Category.assoc, Over.w]) (wtZero i) (fun V V' h a ha => IsWt.res ha h)
    (fun V c => isWt_appLE_of_invariant G.hom (fun Z t g => by rw [Over.w, Over.w]) ⊤ le_top c)
    (fun U => (hd U).1)
    (fun U V e a ha => (hd U).2.2 _ fun Z t g h₁ h₂ => by
      rw [isWt_appLE_of_isGrpPullback hF hT e.ge 0 a ha Z t g h₁ h₂, ← chV_val, chV_zero, Units.val_one,
        _root_.one_mul])
    {U | IsAffineOpen U ∧ ∀ χ, χ ∈ unitWts Q₀.i (Q₀.q.left ⁻¹ᵁ U)} (fun U hU => hU.1)
    (fun U hU f => ⟨hU.1.basicOpen f, fun χ =>
      unitWts_mono (Q₀.q.left.preimage_mono (Q₀.B.left.basicOpen_le f)) (hU.2 χ)⟩)
    (exists_affine_unitWts Q₀)
    (fun U hU V e c => lft U hU.1 V e 0 _ (by
      rw [Scheme.Hom.app_eq_appLE]
      exact isWt_appLE_of_invariant Q₀.q.left (fun Z t g => congrArg (·.left) (act_comp_q Q₀ t g)) U le_rfl c))
    (fun U hU V e a ha => (gr U hU.1 V e).mem_map J _ a
      ((surjective_and_ker hF.1 (aff U hU.1 V e) e).2.le ha))
    (fun U hU V e a V' h e' => (gr U hU.1 V e).isLocalization (aff U hU.1 V e) a V' h e' (by
      obtain ⟨c, hc⟩ := (hd U).2.2 ((F.appLE V _ e.ge).hom a.1) fun Z t g h₁ h₂ => by
        rw [isWt_appLE_of_isGrpPullback hF hT e.ge 0 a.1 a.2 Z t g h₁ h₂, ← chV_val, chV_zero, Units.val_one,
          _root_.one_mul]
      refine gr _ (hU.1.basicOpen c) V' ?_
      rw [e', Scheme.preimage_basicOpen Q₀.q.left, hc, Scheme.basicOpen_appLE, eq_comm, inf_eq_right, ← e]
      exact F.preimage_mono (G.left.basicOpen_le _)))
  have hp : ∀ V : B.Opens, F ⁻¹ᵁ q ⁻¹ᵁ V = Q₀.q.left ⁻¹ᵁ j ⁻¹ᵁ V := fun V => by
    rw [← Scheme.Hom.comp_preimage, ← hsq, Scheme.Hom.comp_preimage]
  refine ⟨Over.mk s, Over.homMk q hqs, j, hj, hsq, isAffineHom_of_forall_exists_isAffineOpen q fun b => ?_,
    fun b => ?_⟩
  · obtain ⟨V, hb, hU, hV, -⟩ := H b
    exact ⟨V, hb, hV, aff _ hU.1 _ (hp V)⟩
  · obtain ⟨V, hb, hU, hV, h₁, h₂⟩ := H b
    refine ⟨V, hb, hV, h₂, h₁, st _ _ (hp V), exists_units_hom (V := q ⁻¹ᵁ V) fun χ => ?_⟩
    obtain ⟨u, hu⟩ := hU.2 χ
    obtain ⟨x, hx, e⟩ := lft _ hU.1 _ (hp V) χ _ hu
    obtain ⟨hs, hk⟩ := surjective_and_ker hF.1 (aff _ hU.1 _ (hp V)) (hp V)
    obtain ⟨y, hy⟩ := hs (u⁻¹).val
    have h1 : x * y - 1 ∈ J.map (baseMap G.hom (q ⁻¹ᵁ V)) := by
      rw [← hk, RingHom.mem_ker, map_sub, map_mul, e, hy, Units.mul_inv, map_one, sub_self]
    obtain ⟨n, hn⟩ := hJ
    have h2 : IsNilpotent (x * y - 1) := ⟨n, by
      have := Ideal.pow_mem_pow h1 n
      rw [← Ideal.map_pow, hn] at this
      simpa using this⟩
    have h3 : IsUnit (x * y) := by simpa using h2.isUnit_add_one
    obtain ⟨v, rfl⟩ := isUnit_of_mul_isUnit_left h3
    exact ⟨v, hx⟩
end GlobalTheory.TorusQuotientLift
