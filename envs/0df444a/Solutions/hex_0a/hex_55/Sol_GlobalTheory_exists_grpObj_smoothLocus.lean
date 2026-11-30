-- Prove2me | solution 1 for GlobalTheory.exists_grpObj_smoothLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:46:49.660878+00:00
-- url     : https://prove2.me/submissions/481bd3b7-3712-4e5b-9ec7-2e963c851620

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_80.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_OverHomEqIffForallIsAlgClosedAlgebra
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_ac.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfLocallyRel
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNegOriginSmoothLocus
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointEquivSmoothLocus
import Theorems.hex_5d.hex_96.Thm_GlobalTheory_WeierstrassCurve_exists_point_equiv_smoothLocus
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_71.hex_57.Thm_GlobalTheory_WeierstrassCurve_exists_neg_origin_smoothLocus
import Theorems.hex_e2.hex_62.Thm_GlobalTheory_exists_add_smoothLocus
import Theorems.hex_c3.hex_9e.Thm_GlobalTheory_over_hom_eq_iff_forall_field_algebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open WeierstrassCurve
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (W : WeierstrassCurve R) (U : (GlobalTheory.WeierstrassCurve.scheme W).Opens), (∀ (k : Type) [Field k] (ρ : R →+* k) (P : Fin 3 → k) (h : GlobalTheory.WeierstrassCurve.IsUnimodularSol (W.map ρ) P), ⊤ ≤ GlobalTheory.WeierstrassCurve.ptHom W ρ P h ⁻¹ᵁ U ↔ (W.map ρ).toProjective.Nonsingular P) → Smooth (U.ι ≫ GlobalTheory.WeierstrassCurve.toSpec W) → GeometricallyIntegral (U.ι ≫ GlobalTheory.WeierstrassCurve.toSpec W) → ∃ _ : GrpObj (Over.mk (U.ι ≫ GlobalTheory.WeierstrassCurve.toSpec W)), IsCommMonObj (Over.mk (U.ι ≫ GlobalTheory.WeierstrassCurve.toSpec W)) ∧ (η[(Over.mk (U.ι ≫ GlobalTheory.WeierstrassCurve.toSpec W))]).left ≫ U.ι = GlobalTheory.WeierstrassCurve.zero W ∧ (∀ (k : Type) [Field k] (ρ : R →+* k) (x y : Over.mk (Spec.map (CommRingCat.ofHom ρ)) ⟶ (Over.mk (U.ι ≫ GlobalTheory.WeierstrassCurve.toSpec W))) (P Q : Fin 3 → k) (hP : GlobalTheory.WeierstrassCurve.IsUnimodularSol (W.map ρ) P) (hQ : GlobalTheory.WeierstrassCurve.IsUnimodularSol (W.map ρ) Q), x.left ≫ U.ι = GlobalTheory.WeierstrassCurve.ptHom W ρ P hP → y.left ≫ U.ι = GlobalTheory.WeierstrassCurve.ptHom W ρ Q hQ → ∃ h : GlobalTheory.WeierstrassCurve.IsUnimodularSol (W.map ρ) ((W.map ρ).toProjective.add P Q), (lift x y ≫ μ[(Over.mk (U.ι ≫ GlobalTheory.WeierstrassCurve.toSpec W))]).left ≫ U.ι = GlobalTheory.WeierstrassCurve.ptHom W ρ _ h) := by
  intro R _ _ _ W U hU hs hg
  classical
  obtain ⟨m, hm⟩ := exists_add_smoothLocus R W U hU hs hg
  obtain ⟨i, e, he, hi⟩ := exists_neg_origin_smoothLocus R W U hU
  let G : Over (Spec (.of R)) := Over.mk (U.ι ≫ toSpec W)
  have hG : IsIntegral (U : Scheme) :=
    GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (U.ι ≫ toSpec W)
  have hN : IsLocallyNoetherian (U : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ toSpec W)
  have hG₁ : IsIntegral G.left := hG
  have hG₂ : IsIntegral (pullback (U.ι ≫ toSpec W) (U.ι ≫ toSpec W)) := inferInstance
  have hG₂' : IsIntegral (G ⊗ G).left := hG₂
  have hN₂ : IsLocallyNoetherian (G ⊗ G).left :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst (U.ι ≫ toSpec W) (U.ι ≫ toSpec W))
  have hG₃ : IsIntegral ((G ⊗ G) ⊗ G).left := inferInstanceAs (IsIntegral
    (pullback (G ⊗ G).hom (U.ι ≫ toSpec W)))
  have hsep : IsSeparated G.hom := inferInstanceAs (IsSeparated (U.ι ≫ toSpec W))
  have H : ∀ (k : Type) [Field k] [Algebra R k], ∃ (M : Type) (_ : AddCommGroup M)
      (c : M ≃ (specOver R k ⟶ G)), toUnit _ ≫ e = c 0 ∧
        (∀ a b, lift (c a) (c b) ≫ m = c (a + b)) ∧ ∀ a, c a ≫ i = c (-a) := by
    intro k _ _
    obtain ⟨c, hc⟩ := exists_point_equiv_smoothLocus W U hU k
    refine ⟨_, inferInstance, c, ?_, ?_, ?_⟩
    · refine Over.OverMorphism.ext ((cancel_mono U.ι).mp ?_)
      rw [hc, ofProjectivePoint_zero, zeroOver_left]
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) he)
    · rintro @⟨⟨P⟩, hP⟩ @⟨⟨Q⟩, hQ⟩
      obtain ⟨h, e'⟩ := hm k (algebraMap R k) (c ⟨hP⟩) (c ⟨hQ⟩) P Q (.of_nonsingular hP)
        (.of_nonsingular hQ) (hc _) (hc _)
      refine Over.OverMorphism.ext ((cancel_mono U.ι).mp (e'.trans ?_))
      rw [hc]
      rfl
    · rintro @⟨⟨P⟩, hP⟩
      obtain ⟨h, e'⟩ := hi k (algebraMap R k) (c ⟨hP⟩) P (.of_nonsingular hP) (hc _)
      refine Over.OverMorphism.ext ((cancel_mono U.ι).mp (e'.trans ?_))
      rw [hc]
      rfl
  letI : GrpObj G := grpObjOfFieldPoints e m i H
  refine ⟨this, ⟨?_⟩, he, hm⟩
  refine over_hom_eq_iff_forall_field_algebra.mpr fun k _ _ x => ?_
  obtain ⟨M, _, c, h₀, h₁, h₂⟩ := H k
  obtain ⟨a, ha⟩ := c.surjective (x ≫ fst _ _)
  obtain ⟨b, hb⟩ := c.surjective (x ≫ snd _ _)
  obtain rfl : x = lift (c a) (c b) :=
    CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, ha]) (by rw [lift_snd, hb])
  change lift (c a) (c b) ≫ (β_ G G).hom ≫ m = lift (c a) (c b) ≫ m
  rw [lift_braiding_hom_assoc, h₁, h₁, add_comm]
end GlobalTheory
