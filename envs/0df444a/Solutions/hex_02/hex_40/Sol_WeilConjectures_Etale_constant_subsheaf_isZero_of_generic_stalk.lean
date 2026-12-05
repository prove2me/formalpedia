-- Prove2me | solution 1 for WeilConjectures.Etale.constant_subsheaf_isZero_of_generic_stalk
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:00.636793+00:00
-- url     : https://prove2.me/submissions/67d34fc0-8a91-440e-bdc9-adf95d92f004

import Mathlib
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.constant_subsheaf_isZero_of_generic_stalk`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale
open WeilConjectures.Etale

private theorem generic_mem_etale_range (Y T : Scheme.{0})
    [instIrreducible : IrreducibleSpace Y] (q : T ⟶ Y)
    [instEtale : Etale q] [instNonempty : Nonempty T] :
    genericPoint Y ∈ Set.range q := by
  have hopen : IsOpen (Set.range q) := by
    simpa only [Set.image_univ] using q.isOpenMap _ isOpen_univ
  apply ((genericPoint_spec Y).mem_open_set_iff hopen).2
  obtain ⟨t⟩ := instNonempty
  exact ⟨q t, Set.mem_univ _, ⟨t, rfl⟩⟩

private theorem generic_point_lifts (Y T : Scheme.{0})
    [instIrreducible : IrreducibleSpace Y] (q : T ⟶ Y)
    [instEtale : Etale q] [instNonempty : Nonempty T]
    (Ω : Type) [instField : Field Ω] [instSepClosed : IsSepClosed Ω]
    (η : Spec (CommRingCat.of Ω) ⟶ Y)
    (hη : η (default : Spec (CommRingCat.of Ω)) = genericPoint Y) :
    ∃ l : Spec (CommRingCat.of Ω) ⟶ T, l ≫ q = η := by
  obtain ⟨t, ht⟩ := generic_mem_etale_range Y T q
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed q η t (by rw [ht, hη])
  exact ⟨l, hl⟩

private theorem etale_empty_sections_subsingleton
    {Y : Scheme.{0}} (G : SmallEtaleAbelianSheaf Y) (U : SmallEtaleSite Y)
    [instEmpty : IsEmpty U.left] : Subsingleton (ToType (G.obj.obj (Opposite.op U))) := by
  let E : PEmpty.{1} → SmallEtaleSite Y := fun _ => U
  let e : ∀ a, E a ⟶ U := fun a => a.elim
  have hcov : (⋃ a, Set.range (e a).left) = Set.univ := by
    ext x
    exact (IsEmpty.false x).elim
  have hbot : (⊥ : Sieve U) ∈ smallEtaleSiteTopology Y U := by
    simpa only [Sieve.ofArrows, Presieve.ofArrows_of_isEmpty, Sieve.generate_bot] using
      (Scheme.ofArrows_mem_smallEtaleTopology_iff e).2 hcov
  have hterminal := G.isTerminalOfBotCover U hbot
  have hzero : IsZero (G.obj.obj (Opposite.op U)) :=
    IsZero.of_iso (isZero_zero _)
      ((isZero_zero _).isoIsTerminal hterminal).symm
  exact AddCommGrpCat.subsingleton_of_isZero hzero

private theorem constant_unit_germ_injective
    {Y : Scheme.{0}} (Ω : Type) [instField : Field Ω] [instSepClosed : IsSepClosed Ω]
    (eta : Spec (CommRingCat.of Ω) ⟶ Y) (A : Ab.{1})
    (V : SmallEtaleSite Y) (v : (Scheme.pointSmallEtale eta).fiber.obj V) :
    Function.Injective (fun a : ToType A =>
      (Scheme.pointSmallEtale eta).toPresheafFiber V v
        ((constantSheaf (smallEtaleSiteTopology Y) Ab.{1}).obj A).obj
        ((toSheafify (smallEtaleSiteTopology Y)
          ((Functor.const (SmallEtaleSite Y)ᵒᵖ).obj A)).app (op V) a)) := by
  let J := smallEtaleSiteTopology Y
  let pt := Scheme.pointSmallEtale eta
  let P : (SmallEtaleSite Y)ᵒᵖ ⥤ Ab.{1} := (Functor.const _).obj A
  let u := toSheafify J P
  have hcompat : ∀ ⦃V W : SmallEtaleSite Y⦄ (f : V ⟶ W) (x : pt.fiber.obj V),
      P.map f.op ≫ 𝟙 A = 𝟙 A := by
    intro V W f x
    exact Category.id_comp (𝟙 A)
  let d : pt.presheafFiber.obj P ⟶ A :=
    pt.presheafFiberDesc (P := P) (fun _ _ => 𝟙 A) hcompat
  have hIso : IsIso (pt.presheafFiber.map u) :=
    GrothendieckTopology.Point.W_isInvertedBy_presheafFiber pt u
      (GrothendieckTopology.W_toSheafify J P)
  let r : pt.presheafFiber.obj (sheafify J P) ⟶ A :=
    inv (pt.presheafFiber.map u) (I := hIso) ≫ d
  have hfac : u.app (op V) ≫
      pt.toPresheafFiber V v (sheafify J P) ≫ r = 𝟙 A := by
    dsimp only [r]
    rw [← pt.toPresheafFiber_naturality_assoc, IsIso.hom_inv_id_assoc]
    exact pt.toPresheafFiber_presheafFiberDesc (P := P) (fun _ _ => 𝟙 A) hcompat V v
  have hleft : Function.LeftInverse (fun z => r z)
      (fun a : ToType A => pt.toPresheafFiber V v (sheafify J P) (u.app (op V) a)) := by
    intro a
    exact congrArg (fun f : A ⟶ A => f a) hfac
  exact hleft.injective

private theorem constant_value_eq_zero_of_generic_stalk
    (Y : Scheme.{0}) [instIrreducible : IrreducibleSpace Y]
    (n : ℕ) (Ω : Type) [instField : Field Ω] [instSepClosed : IsSepClosed Ω]
    (eta : Spec (CommRingCat.of Ω) ⟶ Y)
    (hEta : eta (default : Spec (CommRingCat.of Ω)) = genericPoint Y)
    (G : SmallEtaleAbelianSheaf Y) (i : G ⟶ constZN Y n)
    (hG : IsZero ((Scheme.pointSmallEtale eta).sheafFiber.obj G))
    (V : SmallEtaleSite Y) [instV : Nonempty V.left]
    (s : ToType (G.obj.obj (op V))) (a : ToType (ZN n))
    (ha : (toSheafify (smallEtaleSiteTopology Y)
        ((Functor.const (SmallEtaleSite Y)ᵒᵖ).obj (ZN n))).app (op V) a =
      i.hom.app (op V) s) : a = 0 := by
  obtain ⟨l, hl⟩ := generic_point_lifts Y V.left V.hom Ω eta hEta
  let pt := Scheme.pointSmallEtale eta
  let v : pt.fiber.obj V := Over.homMk l hl
  have hs : pt.toPresheafFiber V v G.obj s = 0 := by
    have hsub : Subsingleton (ToType (pt.sheafFiber.obj G)) :=
      AddCommGrpCat.subsingleton_of_isZero hG
    exact hsub.elim _ _
  have hit : pt.toPresheafFiber V v (constZN Y n).obj
      ((toSheafify (smallEtaleSiteTopology Y)
        ((Functor.const (SmallEtaleSite Y)ᵒᵖ).obj (ZN n))).app (op V) a) = 0 := by
    rw [ha]
    change (i.hom.app (op V) ≫ pt.toPresheafFiber V v (constZN Y n).obj) s = 0
    rw [← pt.toPresheafFiber_naturality]
    change pt.sheafFiber.map i (pt.toPresheafFiber V v G.obj s) = 0
    rw [hs]
    exact map_zero _
  apply constant_unit_germ_injective Ω eta (ZN n) V v
  beta_reduce
  refine hit.trans ?_
  simp only [map_zero]
  try exact (map_zero ((Scheme.pointSmallEtale eta).toPresheafFiber V v
    ((constantSheaf (smallEtaleSiteTopology Y) Ab.{1}).obj (ZN n)).obj).hom).symm

private theorem generic_section_zero
    (Y : Scheme.{0}) [instNoetherian : IsLocallyNoetherian Y]
    [instIrreducible : IrreducibleSpace Y]
    (hNormal : ∀ x : Y.nilradical.subscheme,
      IsDomain (Y.nilradical.subscheme.presheaf.stalk x) ∧
        IsIntegrallyClosed (Y.nilradical.subscheme.presheaf.stalk x))
    (n : ℕ) (Ω : Type) [instField : Field Ω]
    [instSepClosed : IsSepClosed Ω] (η : Spec (CommRingCat.of Ω) ⟶ Y)
    (hη : η (default : Spec (CommRingCat.of Ω)) = genericPoint Y)
    (G : SmallEtaleAbelianSheaf Y) (i : G ⟶ constZN Y n) [instMono : Mono i]
    (hG : IsZero ((Scheme.pointSmallEtale η).sheafFiber.obj G))
    (U : SmallEtaleSite Y) (s : ToType (G.obj.obj (Opposite.op U))) : s = 0 := by
  let J := smallEtaleSiteTopology Y
  let P := (Functor.const (SmallEtaleSite Y)ᵒᵖ).obj (ZN n)
  let u := toSheafify J P
  let R := Presheaf.imageSieve u (i.hom.app (op U) s)
  have hR : R ∈ J U := Presheaf.imageSieve_mem J u _
  have hSG : Presieve.IsSheaf J (G.obj ⋙ forget Ab.{1}) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget _ G.obj (forget Ab.{1})).mp G.property)
  apply (hSG R hR).isSeparatedFor.ext
  intro V q hq
  obtain ⟨a, ha⟩ := hq
  by_cases hV : Nonempty V.left
  · letI instV : Nonempty V.left := hV
    let t := G.obj.map q.op s
    have hval : u.app (op V) a = i.hom.app (op V) t :=
      ha.trans (NatTrans.naturality_apply i.hom q.op s).symm
    have ha0 : a = 0 :=
      constant_value_eq_zero_of_generic_stalk Y n Ω η hη G i hG V t a hval
    have htImage : i.hom.app (op V) t = 0 := by
      rw [← hval, ha0]
      exact map_zero _
    have hInjective : Function.Injective (i.hom.app (op V)) :=
      (AddCommGrpCat.mono_iff_injective _).mp inferInstance
    have ht : t = 0 := hInjective (by simpa only [map_zero] using htImage)
    exact ht.trans (map_zero (G.obj.map q.op).hom).symm
  · letI instEmpty : IsEmpty V.left := ⟨fun x => hV ⟨x⟩⟩
    exact (etale_empty_sections_subsingleton G V).elim _ _

/-- A subsheaf of a constant sheaf on a curve with normal reduction is zero if its generic stalk is -/
theorem _root_.solution
    (Y : Scheme.{0}) [instNoetherian : IsLocallyNoetherian Y]
    [instIrreducible : IrreducibleSpace Y]
    (hNormal : ∀ x : Y.nilradical.subscheme,
      IsDomain (Y.nilradical.subscheme.presheaf.stalk x) ∧
        IsIntegrallyClosed (Y.nilradical.subscheme.presheaf.stalk x))
    (n : ℕ) (Ω : Type) [instField : Field Ω]
    [instSepClosed : IsSepClosed Ω] (η : Spec (CommRingCat.of Ω) ⟶ Y)
    (hη : η (default : Spec (CommRingCat.of Ω)) = genericPoint Y)
    (G : SmallEtaleAbelianSheaf Y) (i : G ⟶ constZN Y n) [instMono : Mono i]
    (hG : IsZero ((Scheme.pointSmallEtale η).sheafFiber.obj G)) : IsZero G := by
  apply (IsZero.iff_id_eq_zero G).2
  ext U s
  exact generic_section_zero Y hNormal n Ω η hη G i hG U.unop s

end WeilConjectures.Etale
end

end
