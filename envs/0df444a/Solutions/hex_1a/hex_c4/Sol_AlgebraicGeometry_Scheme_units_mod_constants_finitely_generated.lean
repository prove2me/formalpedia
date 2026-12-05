-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.units_mod_constants_finitely_generated
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:03.403268+00:00
-- url     : https://prove2.me/submissions/46c90f15-9de6-4b14-92c3-fe2975652eaa

import Mathlib
import Theorems.hex_7d.hex_25.Thm_Algebra_units_quotient_constants_injective
import Theorems.hex_b3.hex_26.Thm_AlgebraicGeometry_Scheme_boundary_units_mod_constants_finitely_generated
import Theorems.hex_da.hex_39.Thm_AlgebraicGeometry_affine_normalization_units_mod_constants_injective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.Scheme.units_mod_constants_finitely_generated`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.BoundaryUnits
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Scheme
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem group_fg_of_injective
    {G H : Type u} [hG : Group G] [hH : Group H]
    (hcG : ∀ a b : G, a * b = b * a) (hcH : ∀ a b : H, a * b = b * a)
    (φ : G →* H) (hinj : Function.Injective φ) (hfg : Group.FG H) : Group.FG G := by
  letI : CommGroup G := { hG with mul_comm := hcG }
  letI : CommGroup H := { hH with mul_comm := hcH }
  letI instAddFG : AddGroup.FG (Additive H) := GroupFG.iff_add_fg.mp hfg
  letI instFinite : Module.Finite ℤ (Additive H) := Module.Finite.iff_addGroup_fg.mpr instAddFG
  letI instNoetherian : _root_.IsNoetherian ℤ (Additive H) := inferInstance
  have hLinearInj : Function.Injective φ.toAdditive.toIntLinearMap := hinj
  have hFiniteG : Module.Finite ℤ (Additive G) :=
    Module.Finite.of_injective φ.toAdditive.toIntLinearMap hLinearInj
  exact GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp hFiniteG)

private theorem quotient_units_of_injective_sections
    (k : Type u) [hk : Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (p : Y ⟶ X)
    (hinj : Function.Injective p.appTop.hom) :
    ∃ φ : (Γ(X, ⊤)ˣ ⧸ constantUnits k X f ⊤) →*
        (Γ(Y, ⊤)ˣ ⧸ constantUnits k Y (p ≫ f) ⊤),
      Function.Injective φ ∧
      (∀ a : Γ(X, ⊤)ˣ, φ (QuotientGroup.mk a) =
        QuotientGroup.mk ((Units.map p.appTop.hom.toMonoidHom) a)) := by
  let h : Γ(X, ⊤)ˣ →* Γ(Y, ⊤)ˣ := Units.map p.appTop.hom.toMonoidHom
  let a : kˣ →* Γ(X, ⊤)ˣ :=
    Units.map (constantsRingHom k X f ⊤).toMonoidHom
  let b : kˣ →* Γ(Y, ⊤)ˣ :=
    Units.map (constantsRingHom k Y (p ≫ f) ⊤).toMonoidHom
  have hh : Function.Injective h := by
    intro x y hxy
    apply Units.ext
    apply hinj
    exact congrArg Units.val hxy
  have hconst : ∀ t : kˣ, h (a t) = b t := by
    intro t
    apply Units.ext
    simp [h, a, b, constantsRingHom]
    rfl
  let N : Subgroup Γ(X, ⊤)ˣ := constantUnits k X f ⊤
  let M : Subgroup Γ(Y, ⊤)ˣ := constantUnits k Y (p ≫ f) ⊤
  have hle : N ≤ M.comap h := by
    intro x hx
    change x ∈ a.range at hx
    change h x ∈ b.range
    obtain ⟨t, rfl⟩ := hx
    exact ⟨t, (hconst t).symm⟩
  have heq : M.comap h = N := by
    apply le_antisymm
    · intro x hx
      change h x ∈ b.range at hx
      change x ∈ a.range
      obtain ⟨t, ht⟩ := hx
      have hxt : h x = h (a t) := ht.symm.trans (hconst t).symm
      exact ⟨t, (hh hxt).symm⟩
    · exact hle
  let φ := QuotientGroup.map N M h hle
  have hφ : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_map, heq,
      QuotientGroup.map_mk'_self]
  refine ⟨φ, hφ, ?_⟩
  intro x
  rfl

private theorem open_range_units_fg_transport
    (k : Type u) [hk : Field k] {T Y : Scheme.{u}}
    (i : T ⟶ Y) [hi : IsOpenImmersion i]
    (c : Y ⟶ Spec (CommRingCat.of k))
    (hfg : Group.FG (Γ(Y, i.opensRange)ˣ ⧸ constantUnits k Y c i.opensRange)) :
    Group.FG (Γ(T, ⊤)ˣ ⧸ constantUnits k T (i ≫ c) ⊤) := by

  let e : Γ(T, ⊤) ≅ Γ(Y, i.opensRange) :=
    IsOpenImmersion.ΓIso i (⊤ : Y.Opens) ≪≫
      Y.presheaf.mapIso (eqToIso (inf_top_eq i.opensRange).symm).op
  have hmap : i.appTop ≫ e.hom =
      Y.presheaf.map (homOfLE (le_top : i.opensRange ≤ ⊤)).op := by
    show i.appTop ≫ ((IsOpenImmersion.ΓIso i (⊤ : Y.Opens)).hom ≫
      Y.presheaf.map (eqToHom (inf_top_eq i.opensRange).symm).op) = _
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [IsOpenImmersion.app_ΓIso_hom]
    rw [← Functor.map_comp]
    rfl
  have hdiagram :
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (i ≫ c).appTop ≫ e.hom =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ c.appTop ≫
          Y.presheaf.map (homOfLE (le_top : i.opensRange ≤ ⊤)).op := by
    rw [Scheme.Hom.comp_appTop]
    simp only [Category.assoc]
    rw [hmap]
  have hconstants : e.hom.hom.comp (constantsRingHom k T (i ≫ c) ⊤) =
      constantsRingHom k Y c i.opensRange := by
    ext a
    have h := congrArg (fun f : CommRingCat.of k ⟶ Γ(Y, i.opensRange) => f.hom a) hdiagram
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    simp only [constantsRingHom, CommRingCat.hom_comp, RingHom.comp_apply, homOfLE_refl, op_id,
      CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply]
    exact h
  have hinj : Function.Injective e.hom.hom :=
    e.commRingCatIsoToRingEquiv.injective
  obtain ⟨phi, hphi, hphi_mk⟩ := Algebra.units_quotient_constants_injective
    k Γ(T, ⊤) Γ(Y, i.opensRange) e.hom.hom
      (constantsRingHom k T (i ≫ c) ⊤) (constantsRingHom k Y c i.opensRange)
      hinj hconstants
  exact group_fg_of_injective (fun x y => mul_comm x y) (fun x y => mul_comm x y) phi hphi hfg

private theorem normal_open_units_fg
    (k : Type u) [hk : Field k] [hkc : IsAlgClosed k]
    {T Y : Scheme.{u}} (i : T ⟶ Y) [hi : IsOpenImmersion i]
    (c : Y ⟶ Spec (CommRingCat.of k)) [hYint : IsIntegral Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    [hc : IsProper c] [hT : Nonempty T] :
    Group.FG (Γ(T, ⊤)ˣ ⧸ constantUnits k T (i ≫ c) ⊤) := by
  letI instYLocallyNoeth : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian c
  letI instYCompact : CompactSpace Y :=
    QuasiCompact.compactSpace_of_compactSpace c
  letI instYNoeth : IsNoetherian Y := { }
  letI instRangeNonempty : Nonempty i.opensRange :=
    ⟨⟨i (Classical.choice hT), ⟨Classical.choice hT, rfl⟩⟩⟩
  obtain ⟨_, φ, hφ, hφeq, hfg⟩ :=
    boundary_units_mod_constants_finitely_generated k Y hnormal c i.opensRange
  exact open_range_units_fg_transport k i c hfg

private theorem restrict_units_fg
    (k : Type u) [hk : Field k] (X : Scheme.{u}) [hX : IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) [hU : Nonempty U]
    (hfg : Group.FG (Γ(U.toScheme, ⊤)ˣ ⧸
      constantUnits k U.toScheme (U.ι ≫ f) ⊤)) :
    Group.FG (Γ(X, ⊤)ˣ ⧸ constantUnits k X f ⊤) := by
  have hinj : Function.Injective U.ι.appTop.hom := by

    let t : U := Classical.choice hU
    letI instImageNonempty : Nonempty (U.ι ''ᵁ ⊤) :=
      ⟨⟨t.1, ⟨t, Set.mem_univ _, rfl⟩⟩⟩
    rw [Scheme.Opens.ι_appTop]
    apply map_injective_of_isIntegral
  obtain ⟨φ, hφ, hφeq⟩ := quotient_units_of_injective_sections k f U.ι hinj
  exact group_fg_of_injective (fun x y => mul_comm x y) (fun x y => mul_comm x y) φ hφ hfg

/-- $\mathcal O(X)^\times/k^\times$ is finitely generated for an integral variety -/
theorem _root_.solution
    (k : Type u) [hk : Field k] [hkclosed : IsAlgClosed k]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [hXint : IsIntegral X] [hf : LocallyOfFiniteType f] :
    Group.FG (Γ(X, ⊤)ˣ ⧸ constantUnits k X f ⊤) := by
  let x : X := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨U, hUaff, hxU, hUtop⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) (by simp)
  letI instUnonempty : Nonempty U := ⟨⟨x, hxU⟩⟩
  letI instUaff : IsAffine U.toScheme := hUaff
  letI instUint : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  let fU : U.toScheme ⟶ Spec (CommRingCat.of k) := U.ι ≫ f
  letI instUft : LocallyOfFiniteType fU := inferInstance
  obtain ⟨n, chart, e, hZint, hZqs, hchart, he, heOver, hchartOver,
    hj, hfinite, hsurj, hnormInt, hnormal, hproper, hOpen, hpSurj,
    φ, hφ, hφmk, hreflect⟩ :=
      affine_normalization_units_mod_constants_injective k U.toScheme fU
  letI instZint : IsIntegral (e ≫ chart).image := hZint
  letI instZqs : QuasiSeparatedSpace (e ≫ chart).image := hZqs
  let Z := (e ≫ chart).image
  let η := Z.fromSpecStalk (genericPoint Z)
  let ν := η.fromNormalization
  let j := (e ≫ chart).toImage
  let T := pullback ν j
  let p : T ⟶ U.toScheme := pullback.snd ν j
  let i : T ⟶ η.normalization := pullback.fst ν j
  let c : η.normalization ⟶ Spec (CommRingCat.of k) :=
    ν ≫ (e ≫ chart).imageι ≫ ProjSpace.π k n
  letI instTopen : IsOpenImmersion i := hOpen
  letI instNormInt : IsIntegral η.normalization := hnormInt
  letI instNormProper : IsProper c := hproper
  letI instTnonempty : Nonempty T := by
    obtain ⟨t, ht⟩ := hpSurj.surj ⟨x, hxU⟩
    exact ⟨t⟩
  have hfgT : Group.FG (Γ(T, ⊤)ˣ ⧸ constantUnits k T (i ≫ c) ⊤) :=
    normal_open_units_fg k i c hnormal
  have hstructure : i ≫ c = p ≫ fU := by
    calc
      i ≫ c = (pullback.fst ν j ≫ ν) ≫ (e ≫ chart).imageι ≫ ProjSpace.π k n := by
        simp only [i, c, Category.assoc]
      _ = (pullback.snd ν j ≫ j) ≫ (e ≫ chart).imageι ≫ ProjSpace.π k n := by
        rw [pullback.condition]
      _ = p ≫ fU := by
        simp only [p, j, Category.assoc, Scheme.Hom.toImage_imageι_assoc,
          hchartOver, heOver]
  have hfgT' : Group.FG (Γ(T, ⊤)ˣ ⧸ constantUnits k T (p ≫ fU) ⊤) := by
    rw [← hstructure]
    exact hfgT
  exact restrict_units_fg k X f U (hreflect hfgT')

end AlgebraicGeometry.Scheme
end

end
