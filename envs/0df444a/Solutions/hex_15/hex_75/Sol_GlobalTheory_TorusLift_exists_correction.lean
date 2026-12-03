-- Prove2me | solution 1 for GlobalTheory.TorusLift.exists_correction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:35:17.307468+00:00
-- url     : https://prove2.me/submissions/1965c2ad-fb69-4e7e-be50-de477a921319

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomEqOneOfNilpotent
import Definitions.hex_ce.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsPullbackCompIsoMonHom
import Definitions.hex_d9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfIsAffinePullbackQuotientOfIsNilpotent
import Definitions.hex_b2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPushoutQuotientMap
import Definitions.hex_8b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsMonHomSplitTorusOfSqEqBot
import Definitions.hex_ec.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PreimageEqTopOfSurjective
import Theorems.hex_97.hex_b7.Thm_GlobalTheory_TorusLift_map_left_fst
import Theorems.hex_7a.hex_0d.Thm_GlobalTheory_TorusLift_map_eq_iff
import Theorems.hex_1d.hex_1b.Thm_GlobalTheory_TorusLift_isMonHom_map_iff
import Theorems.hex_b6.hex_0f.Thm_GlobalTheory_TorusLift_preimage_eq_top_of_surjective
import Theorems.hex_5c.hex_75.Thm_GlobalTheory_TorusLift_surjective_specMap
import Theorems.hex_ea.hex_02.Thm_GlobalTheory_TorusLift_exists_lift
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_01.hex_ce.Thm_GlobalTheory_exists_isMonHom_splitTorus_of_sq_eq_bot
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_cc.hex_af.Thm_GlobalTheory_splitTorus_baseChange
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0


section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TorusLift
section General
variable {S S' S'' : Scheme.{0}}
end General
private theorem exists_factor_through_quotient_of_surjective {A : Type} [CommRing A] (J : Ideal A) {C : CommRingCat.{0}}
    (β : CommRingCat.of A ⟶ C) (hβ : Function.Surjective β) (hker : RingHom.ker β.hom = J) :
    ∃ (g0 : C ⟶ CommRingCat.of (A ⧸ J)) (d0 : CommRingCat.of (A ⧸ J) ⟶ C),
      β ≫ g0 = CommRingCat.ofHom (Ideal.Quotient.mk J) ∧
        CommRingCat.ofHom (Ideal.Quotient.mk J) ≫ d0 = β := by
  subst hker
  let e := RingHom.quotientKerEquivOfSurjective (f := β.hom) hβ
  refine ⟨CommRingCat.ofHom e.symm.toRingHom, CommRingCat.ofHom e.toRingHom, ?_, ?_⟩
  · ext a
    change e.symm (β.hom a) = Ideal.Quotient.mk _ a
    rw [RingEquiv.symm_apply_eq]
    rfl
  · ext a
    rfl
private theorem pullback_map_eq_iff_and_isMonHom_iff {S S' S'' : Scheme.{0}} {p : S' ⟶ S} {q : S'' ⟶ S} (s : S'' ⟶ S')
    (t : S' ⟶ S'') (hq : q = s ≫ p) (hp : p = t ≫ q) {V W : Over S} [GrpObj V] [GrpObj W]
    (f g : V ⟶ W) :
    ((Over.pullback p).map f = (Over.pullback p).map g ↔
        (Over.pullback q).map f = (Over.pullback q).map g) ∧
      (IsMonHom ((Over.pullback p).map f) ↔ IsMonHom ((Over.pullback q).map f)) := by
  refine ⟨⟨fun h => (map_eq_iff hq f g).2 (by rw [h]), fun h => (map_eq_iff hp f g).2 (by rw [h])⟩,
    ⟨fun h => (isMonHom_map_iff hq f).2 (by infer_instance),
      fun h => (isMonHom_map_iff hp f).2 (by infer_instance)⟩⟩
private theorem preimage_eq_univ_of_pullback_map_eq {S S' : Scheme.{0}} (p : S' ⟶ S) [Surjective p] {V W : Over S}
    (f g : V ⟶ W) (h : (Over.pullback p).map f = (Over.pullback p).map g) (U : W.left.Opens)
    (hf : f.left ⁻¹ᵁ U = ⊤) : g.left ⁻¹ᵁ U = ⊤ := by
  apply preimage_eq_top_of_surjective (pullback.fst V.hom p)
  rw [← map_left_fst p g, ← h, map_left_fst p f, Scheme.Hom.comp_preimage, hf,
    Scheme.Hom.preimage_top]
private theorem exists_isMonHom_lift_of_isMonHom_baseChange (X : Type) [AddCommGroup X] (n : ℕ) :
    ∀ (A : Type) [CommRing A] [IsLocalRing A] (J : Ideal A), J ^ (n + 1) = ⊥ →
      ∀ {C : CommRingCat.{0}} (β : CommRingCat.of A ⟶ C), Function.Surjective β →
      RingHom.ker β.hom = J → ∀ (G : Over (Spec (CommRingCat.of A))) [GrpObj G] [IsCommMonObj G]
        [Smooth G.hom] (f : splitTorus (Spec (CommRingCat.of A)) X ⟶ G),
        IsMonHom ((Over.pullback (Spec.map β)).map f) → ∀ W : G.left.Opens, IsAffineOpen W →
        f.left ⁻¹ᵁ W = ⊤ → ∃ f' : splitTorus (Spec (CommRingCat.of A)) X ⟶ G, IsMonHom f' ∧
          (Over.pullback (Spec.map β)).map f' = (Over.pullback (Spec.map β)).map f := by
  induction n with
  | zero =>
    intro A _ _ J hJ C β hβ hker G _ _ _ f hf W hW hfW
    obtain ⟨g0, d0, hg0, hd0⟩ := exists_factor_through_quotient_of_surjective J β hβ hker
    have hq : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) = Spec.map g0 ≫ Spec.map β := by
      rw [← hg0, Spec.map_comp]
    have hp : Spec.map β = Spec.map d0 ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
      rw [← hd0, Spec.map_comp]
    have hJ2 : J ^ 2 = ⊥ := by
      rw [pow_one] at hJ
      rw [hJ, pow_two, Ideal.mul_bot]
    obtain ⟨f', hf'1, hf'2⟩ := GlobalTheory.exists_isMonHom_splitTorus_of_sq_eq_bot A J hJ2 X G f
      ((pullback_map_eq_iff_and_isMonHom_iff _ _ hq hp f f).2.1 hf)
    exact ⟨f', hf'1, (pullback_map_eq_iff_and_isMonHom_iff _ _ hq hp f' f).1.2 hf'2⟩
  | succ n ih =>
    intro A _ _ J hJ C β hβ hker G _ _ _ f hf W hW hfW
    obtain ⟨I, hIdef⟩ : ∃ I : Ideal A, I = J ^ (n + 1) := ⟨_, rfl⟩
    have hI2 : I ^ 2 = ⊥ := by
      rw [eq_bot_iff, ← hJ, hIdef, ← pow_mul]
      exact Ideal.pow_le_pow_right (by omega)
    have hIJ : I ≤ J := hIdef ▸ Ideal.pow_le_self (by omega)
    have hItop : I ≠ ⊤ := by
      intro h
      rw [h, pow_two, Ideal.top_mul] at hI2
      exact top_ne_bot hI2
    have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hItop
    have : IsLocalRing (A ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have hIker : I ≤ RingHom.ker β.hom := hker ▸ hIJ
    let β' : CommRingCat.of (A ⧸ I) ⟶ C :=
      CommRingCat.ofHom (Ideal.Quotient.lift I β.hom (fun a ha => (RingHom.mem_ker).1 (hIker ha)))
    have hββ : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ β' = β := by
      ext a
      rfl
    have hβ' : Function.Surjective β' := by
      intro c
      obtain ⟨a, rfl⟩ := hβ c
      exact ⟨Ideal.Quotient.mk I a, rfl⟩
    have hker' : RingHom.ker β'.hom = J.map (Ideal.Quotient.mk I) := by
      simp only [β', CommRingCat.hom_ofHom]
      rw [← hker]
      exact Ideal.ker_quotient_lift _ hIker
    have hJ' : (J.map (Ideal.Quotient.mk I)) ^ (n + 1) = ⊥ := by
      rw [← Ideal.map_pow, ← hIdef, Ideal.map_quotient_self]
    have hSpec : Spec.map β = Spec.map β' ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
      rw [← hββ, Spec.map_comp]
    have hsurjβ' : Surjective (Spec.map β') :=
      surjective_specMap β' hβ' ⟨n + 1, by rw [hker', hJ', Ideal.zero_eq_bot]⟩
    have hInil : IsNilpotent I := ⟨2, by rw [hI2, Ideal.zero_eq_bot]⟩
    have : Smooth ((Over.pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj G).hom := by
      show Smooth (pullback.snd G.hom _)
      infer_instance
    obtain ⟨e, he, -⟩ := GlobalTheory.splitTorus_baseChange (Spec (CommRingCat.of A))
      (Spec (CommRingCat.of (A ⧸ I))) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) X
    obtain ⟨f₁, hf₁def⟩ : ∃ f₁, f₁ = e.hom ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).map f := ⟨_, rfl⟩
    let W' : ((Over.pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj G).left.Opens :=
      pullback.fst G.hom (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ⁻¹ᵁ W
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    have : IsClosedImmersion (pullback.fst G.hom (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))) :=
      inferInstance
    have hW' : IsAffineOpen W' := hW.preimage _
    have hf₁W : f₁.left ⁻¹ᵁ W' = ⊤ := by
      have h1 : f₁.left ≫ pullback.fst G.hom (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) =
          (e.hom.left ≫ pullback.fst _ _) ≫ f.left := by
        rw [hf₁def, Over.comp_left, Category.assoc, map_left_fst, Category.assoc]
      change (f₁.left ≫ pullback.fst G.hom _) ⁻¹ᵁ W = ⊤
      rw [h1, Scheme.Hom.comp_preimage, hfW, Scheme.Hom.preimage_top]
    have hf₁ : IsMonHom ((Over.pullback (Spec.map β')).map f₁) := by
      have h2 : IsMonHom ((Over.pullback (Spec.map β')).map
          ((Over.pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).map f)) :=
        (isMonHom_map_iff hSpec f).1 hf
      rw [hf₁def, Functor.map_comp]
      infer_instance
    obtain ⟨f₂, hf₂, hf₂eq⟩ := ih (A ⧸ I) (J.map (Ideal.Quotient.mk I)) hJ' β' hβ' hker'
      ((Over.pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj G) f₁ hf₁ W' hW' hf₁W
    have hf₂W : f₂.left ⁻¹ᵁ W' = ⊤ := preimage_eq_univ_of_pullback_map_eq (Spec.map β') f₁ f₂ hf₂eq.symm W' hf₁W
    obtain ⟨F, -, hF⟩ := exists_lift I hInil X G (e.inv ≫ f₂) hW (by
      change e.inv.left ⁻¹ᵁ (f₂.left ⁻¹ᵁ W') = ⊤
      rw [hf₂W]
      rfl)
    have hFmon : IsMonHom ((Over.pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).map F) := by
      rw [hF]
      infer_instance
    obtain ⟨F', hF'1, hF'2⟩ := GlobalTheory.exists_isMonHom_splitTorus_of_sq_eq_bot A I hI2 X G F hFmon
    refine ⟨F', hF'1, ?_⟩
    rw [map_eq_iff hSpec, hF'2, hF, Functor.map_comp, hf₂eq, hf₁def, Functor.map_comp,
      ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
end GlobalTheory.TorusLift
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusLift
namespace GlobalTheory.TorusLift
theorem _root_.solution {A : Type} [CommRing A] (J : Ideal A) (hJ : IsNilpotent J) (X : Type)
    [AddCommGroup X] : IsNilpotent J → IsLocalRing A → ∀ {C : CommRingCat.{0}}
      (β : CommRingCat.of A ⟶ C), Function.Surjective β → RingHom.ker β.hom = J →
      ∀ (G : Over (Spec (CommRingCat.of A))) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
        (f : splitTorus (Spec (CommRingCat.of A)) X ⟶ G),
        IsMonHom ((Over.pullback (Spec.map β)).map f) → ∀ W : G.left.Opens, IsAffineOpen W →
        f.left ⁻¹ᵁ W = ⊤ → ∃ f' : splitTorus (Spec (CommRingCat.of A)) X ⟶ G, IsMonHom f' ∧
          (Over.pullback (Spec.map β)).map f' = (Over.pullback (Spec.map β)).map f := by
  intro _ hloc C β hβ hker G _ _ _ f hf W hW hfW
  obtain ⟨n, hn⟩ := hJ
  cases n with
  | zero =>
    exfalso
    rw [pow_zero, Ideal.one_eq_top, Ideal.zero_eq_bot] at hn
    exact top_ne_bot hn
  | succ n =>
    exact exists_isMonHom_lift_of_isMonHom_baseChange X n A J (by rw [hn, Ideal.zero_eq_bot]) β hβ hker G f hf W hW hfW
end GlobalTheory.TorusLift
