-- Prove2me | Definitions.hex_c8.hex_6c.Def_WeilConjectures_HigherDirectImage_CurveRadIntStalk
-- name    : WeilConjectures_HigherDirectImage_CurveRadIntStalk
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T17:59:53.362001+00:00
-- url     : https://prove2.me/theorems/c86c8844-7250-5d49-9804-50952759cabe
-- title:
--   Points and stalks along integral radicial morphisms
-- statement:
--   For $g:Y\to X$ integral and surjective, geometric points with algebraically closed field lift to $Y$; if moreover $g$ is universally injective, the comparison maps $(g_*G)_{\bar s}\to G_{\bar t}$ are injective.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a9.hex_50.Def_WeilConjectures_HigherDirectImage_CurveRadUnit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Points and stalks along integral radicial morphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Res

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}} (g : Y ⟶ X) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

lemma nonempty_fibPt_integral [IsIntegralHom g] [Surjective g] (s : Spec (.of Ω) ⟶ X) :
    Nonempty (FibPt g s) := by
  obtain ⟨B, ψ, e, hψ, he⟩ := exists_spec_model_integral g s
  have : Surjective (pullback.fst s g) := MorphismProperty.pullback_fst _ _ ‹_›
  obtain ⟨y, -⟩ := (pullback.fst s g).surjective (default : PrimeSpectrum Ω)
  have : Nontrivial B := RingHom.domain_nontrivial (Ideal.Quotient.mk (e.hom y).asIdeal)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let _ : Algebra Ω B := ψ.hom.toAlgebra
  let _ : Field (B ⧸ m) := Ideal.Quotient.field m
  have : Algebra.IsIntegral Ω B := ⟨hψ⟩
  have : Algebra.IsAlgebraic Ω (B ⧸ m) := inferInstance
  let ρ : (B ⧸ m) →ₐ[Ω] Ω := IsAlgClosed.lift
  let r : B ⟶ CommRingCat.of Ω := CommRingCat.ofHom (ρ.toRingHom.comp (Ideal.Quotient.mk m))
  have hr : ψ ≫ r = 𝟙 _ := by
    ext a
    exact ρ.commutes a
  refine ⟨⟨Spec.map r ≫ e.inv ≫ pullback.snd s g, ?_⟩⟩
  have he' : e.inv ≫ pullback.fst s g = Spec.map ψ := by rw [← he, Iso.inv_hom_id_assoc]
  simp only [Category.assoc]
  rw [← pullback.condition, ← Category.assoc e.inv, he', ← Category.assoc, ← Spec.map_comp, hr,
    Spec.map_id, Category.id_comp]

set_option maxHeartbeats 1600000 in

theorem stalkMap_injective_integral [IsIntegralHom g] [UniversallyInjective g]
    (s : Spec (.of Ω) ⟶ X) (G : SmallEtaleAbelianSheaf Y) (t : FibPt g s) :
    Function.Injective (stalkMap g s G t) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨V, x, σ, rfl⟩ := (Scheme.pointSmallEtale s).toPresheafFiber_jointly_surjective z
  have h1 : (Scheme.pointSmallEtale t.1).toPresheafFiber ((smallEtaleBaseChange g).obj V)
      (liftPt g s t x) G.obj σ = (Scheme.pointSmallEtale t.1).toPresheafFiber
      ((smallEtaleBaseChange g).obj V) (liftPt g s t x) G.obj 0 := by
    erw [toPresheafFiber_stalkMap_apply] at hz
    exact hz.trans (map_zero _).symm
  obtain ⟨W, k, y, hy, hσ⟩ := ((Scheme.pointSmallEtale t.1).toPresheafFiber_eq_iff' _ _ _ _).1 h1

  let π : ((smallEtaleBaseChange g).obj V).left ⟶ V.left := pullback.fst V.hom g
  have : Etale k.left := by
    have : Etale (k.left ≫ ((smallEtaleBaseChange g).obj V).hom) := by
      rw [MorphismProperty.Over.w k]; exact W.prop
    exact Etale.of_comp k.left ((smallEtaleBaseChange g).obj V).hom
  let O : Set ((smallEtaleBaseChange g).obj V).left := Set.range k.left
  have hO : IsOpen O := k.left.isOpenMap.isOpen_range
  have hC : IsClosed (π '' Oᶜ) := π.isClosedMap _ hO.isClosed_compl
  have : UniversallyInjective π := MorphismProperty.pullback_fst (P := @UniversallyInjective) _ _ ‹_›
  let o : (Spec (.of Ω) : Scheme.{u}) := (default : PrimeSpectrum Ω)
  let v : V.left := x.left o
  have hy₀ : (liftPt g s t x).left o ∈ O := by
    refine ⟨y.left o, ?_⟩
    have := congrArg (fun a ↦ a.left o) hy
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans this
  have hπy₀ : π ((liftPt g s t x).left o) = v := by
    have := congrArg (fun a ↦ a o) (fibLift_fst g s x.left (Over.w x) t)
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans this
  have hv : v ∉ π '' Oᶜ := by
    rintro ⟨z, hz, hzv⟩
    exact hz (π.injective (hzv.trans hπy₀.symm) ▸ hy₀)

  let U : V.left.Opens := ⟨(π '' Oᶜ)ᶜ, hC.isOpen_compl⟩
  let V' : X.Etale := MorphismProperty.Over.mk ⊤ (U.ι ≫ V.hom) inferInstance
  let g' : V' ⟶ V := MorphismProperty.Over.homMk U.ι rfl trivial
  have hxr : Set.range x.left ⊆ Set.range U.ι := by
    rintro _ ⟨a, rfl⟩
    have ha : a = o := Subsingleton.elim (α := PrimeSpectrum Ω) a o
    rw [ha, Scheme.Opens.range_ι]
    exact hv
  let xl : Spec (.of Ω) ⟶ V'.left := IsOpenImmersion.lift U.ι x.left hxr
  have hxl : xl ≫ U.ι = x.left := IsOpenImmersion.lift_fac _ _ _
  let x' : (Scheme.pointSmallEtale s).fiber.obj V' := Over.homMk xl (by
    change xl ≫ U.ι ≫ V.hom = s
    rw [← Category.assoc, hxl]
    exact Over.w x)
  have hx' : (Scheme.pointSmallEtale s).fiber.map g' x' = x := by
    apply Over.OverMorphism.ext
    exact hxl

  let j := ((smallEtaleBaseChange g).map g').left
  have hjπ : j ≫ π = pullback.fst V'.hom g ≫ U.ι := by
    change pullback.lift (pullback.fst V'.hom g ≫ g'.left) (pullback.snd V'.hom g) _ ≫
      pullback.fst _ _ = _
    rw [pullback.lift_fst]
    rfl
  have hjO : ∀ w, j w ∈ O := by
    intro w
    by_contra hw
    have h2 : π (j w) ∈ π '' Oᶜ := ⟨_, hw, rfl⟩
    rw [← Scheme.Hom.comp_apply, hjπ, Scheme.Hom.comp_apply] at h2
    have h3 : U.ι (pullback.fst V'.hom g w) ∈ (U : Set V.left) := by
      rw [← Scheme.Opens.range_ι]
      exact ⟨_, rfl⟩
    exact h3 h2

  let P : Y.Etale := MorphismProperty.Over.mk ⊤
    (pullback.snd k.left j ≫ ((smallEtaleBaseChange g).obj V').hom) inferInstance
  let e : P ⟶ (smallEtaleBaseChange g).obj V' :=
    MorphismProperty.Over.homMk (pullback.snd k.left j) rfl trivial
  let m : P ⟶ W := MorphismProperty.Over.homMk (pullback.fst k.left j) (by
    change pullback.fst k.left j ≫ W.hom = pullback.snd k.left j ≫ _
    rw [← MorphismProperty.Over.w k, ← Category.assoc, pullback.condition, Category.assoc,
      MorphismProperty.Over.w ((smallEtaleBaseChange g).map g')]) trivial
  have hme : m ≫ k = e ≫ (smallEtaleBaseChange g).map g' := by
    apply MorphismProperty.Over.Hom.ext
    exact pullback.condition
  have hcov : ⋃ _ : Unit, Set.range e.left = Set.univ := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_const]
    obtain ⟨a, ha⟩ := hjO w
    obtain ⟨z, -, hz2⟩ := Scheme.Pullback.exists_preimage_pullback a w ha
    exact ⟨z, hz2⟩
  have hσ' : G.obj.map ((smallEtaleBaseChange g).map g').op σ = 0 := by
    refine isSeparated_ofArrows G (fun _ : Unit ↦ e) hcov (fun _ ↦ ?_)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← hme, op_comp,
      Functor.map_comp, ConcreteCategory.comp_apply, hσ, map_zero, map_zero, map_zero]
  rw [← hx', ← GrothendieckTopology.Point.toPresheafFiber_w_apply]
  change (Scheme.pointSmallEtale s).toPresheafFiber V' x' ((smallEtalePushforward g).obj G).obj
    (G.obj.map ((smallEtaleBaseChange g).map g').op σ) = 0
  rw [hσ']
  exact map_zero _

end WeilConjectures.HigherDirectImage.Res


