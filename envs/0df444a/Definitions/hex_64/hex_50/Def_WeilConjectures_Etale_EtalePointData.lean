-- Prove2me | Definitions.hex_64.hex_50.Def_WeilConjectures_Etale_EtalePointData
-- name    : WeilConjectures_Etale_EtalePointData
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:46:41.299503+00:00
-- url     : https://prove2.me/theorems/6450a0b6-5550-56c9-8453-4ea564666c23
-- title:
--   Geometric points of étale objects and the point data of the small étale site
-- statement:
--   Let $X$ be a scheme (universe $u$), $\Omega$ a field and $P$ a set of morphisms $\operatorname{Spec}\Omega\to X$.
--   - `etalePt P`: the functor on étale $X$-schemes sending $V$ to the set of $l:\operatorname{Spec}\Omega\to V$ whose composite to $X$ lies in $P$.
--   - Wide pullbacks: `wpCone`, `wpIsLimit` (the underlying scheme of a wide pullback of étale objects is a wide pullback of schemes), lifts and uniqueness; `wpSplit` and `wpOne` decompose a wide pullback over $n+2$ objects as a pullback and over one object as that object.
--   - `qcObj X`: étale $X$-schemes with quasi-compact source; stable under isomorphism and pullback when $X$ is locally noetherian; étale objects over a locally noetherian $X$ are locally noetherian (instance).
--   - For $\Omega$ separably closed: points lift along covering sieves (`jointly_etalePt`); quasi-compact objects have finite quasi-compact refinements of coverings (`refine_etale`); hence `etalePt P` together with `qcObj X` is point data for the étale topology (`pointData_etale`), and so is `etalePt P` with the empty set (`pointData_etale_all`).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement
import Definitions.hex_0d.hex_4b.Def_WeilConjectures_Etale_PointSheaf
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Geometric points of étale objects and the point data of the small étale site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] (P : Set (Spec (.of Ω) ⟶ X))

/-- The functor of `Ω`-points of étale `X`-schemes lying over points of `P`. -/
def etalePt : X.Etale ⥤ Type u where
  obj V := {l : Spec (.of Ω) ⟶ V.left // l ≫ V.hom ∈ P}
  map {V W} f := TypeCat.ofHom fun l ↦ ⟨l.1 ≫ f.left, by
    rw [Category.assoc, MorphismProperty.Over.w f]
    exact l.2⟩
  map_id V := by
    ext l
    simp only [TypeCat.hom_ofHom]
    exact Category.comp_id _
  map_comp f g := by
    ext l
    simp only [TypeCat.hom_ofHom]
    exact (Category.assoc _ _ _).symm

variable {P}

@[simp] lemma etalePt_map_val {V W : X.Etale} (f : V ⟶ W) (l : (etalePt P).obj V) :
    ((etalePt P).map f l).1 = l.1 ≫ f.left := rfl

section Lifts

variable {n : ℕ} {U : X.Etale} (V : Fin (n + 1) → X.Etale) (π : ∀ k, V k ⟶ U)

/-- The cone over the wide cospan of underlying schemes given by compatible morphisms. -/
def wpCone {T : Scheme.{u}} (t : ∀ k, T ⟶ (V k).left)
    (ht : ∀ k, t k ≫ (π k).left = t 0 ≫ (π 0).left) :
    Cone (WidePullbackShape.wideCospan U V π ⋙ etaleToScheme X) where
  pt := T
  π :=
    { app := fun j ↦ match j with
        | none => t 0 ≫ (π 0).left
        | some k => t k
      naturality := by
        rintro _ _ ⟨⟩
        · rw [WidePullbackShape.hom_id, CategoryTheory.Functor.map_id,
            CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        · simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map,
            Category.id_comp, Functor.comp_map]
          exact (ht _).symm }

/-- The underlying scheme of a wide pullback of étale objects is a wide pullback. -/
def wpIsLimit : IsLimit ((etaleToScheme X).mapCone (limit.cone (WidePullbackShape.wideCospan U V π))) :=
  isLimitOfPreserves (etaleToScheme X) (limit.isLimit _)

lemma exists_lift_wp {T : Scheme.{u}} (t : ∀ k, T ⟶ (V k).left)
    (ht : ∀ k, t k ≫ (π k).left = t 0 ≫ (π 0).left) :
    ∃ x : T ⟶ (widePullback U V π).left, ∀ k, x ≫ (WidePullback.π π k).left = t k :=
  ⟨(wpIsLimit V π).lift (wpCone V π t ht), fun k ↦ (wpIsLimit V π).fac (wpCone V π t ht) (some k)⟩

lemma hom_ext_wp {T : Scheme.{u}} (x y : T ⟶ (widePullback U V π).left)
    (h : ∀ k, x ≫ (WidePullback.π π k).left = y ≫ (WidePullback.π π k).left) : x = y := by
  apply (wpIsLimit V π).hom_ext
  rintro (_ | k)
  · have hb : (WidePullback.base π).left = (WidePullback.π π 0).left ≫ (π 0).left := by
      rw [← Over.comp_left]
      exact congr_arg (fun f ↦ f.left) (WidePullback.π_arrow π 0).symm
    change x ≫ (WidePullback.base π).left = y ≫ (WidePullback.base π).left
    rw [hb, ← Category.assoc, h 0, Category.assoc]
  · exact h k

variable {A B : X.Etale} (f : A ⟶ U) (g : B ⟶ U)

lemma exists_lift_pb {T : Scheme.{u}} (a : T ⟶ A.left) (b : T ⟶ B.left)
    (hab : a ≫ f.left = b ≫ g.left) :
    ∃ z : T ⟶ (pullback f g).left, z ≫ (pullback.fst f g).left = a ∧
      z ≫ (pullback.snd f g).left = b := by
  let e := PreservesPullback.iso (etaleToScheme X) f g
  refine ⟨pullback.lift a b hab ≫ e.inv, ?_, ?_⟩
  · rw [Category.assoc]
    erw [PreservesPullback.iso_inv_fst]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc]
    erw [PreservesPullback.iso_inv_snd]
    exact pullback.lift_snd _ _ _

end Lifts

section WideSplit

variable {C : Type*} [Category C] [HasFiniteWidePullbacks C] [HasPullbacks C]

/-- A wide pullback over `n + 2` objects as a pullback of the first with the wide pullback of the others. -/
def wpSplit {n : ℕ} {U : C} (V : Fin (n + 2) → C) (π : ∀ k, V k ⟶ U) :
    widePullback U V π ≅
      pullback (π 0) (WidePullback.base (fun k : Fin (n + 1) ↦ π k.succ)) where
  hom := pullback.lift (WidePullback.π π 0)
    (WidePullback.lift (WidePullback.base π) (fun k ↦ WidePullback.π π k.succ)
      (fun k ↦ WidePullback.π_arrow π k.succ))
    (by rw [WidePullback.lift_base, WidePullback.π_arrow])
  inv := WidePullback.lift (pullback.fst _ _ ≫ π 0)
    (Fin.cases (motive := fun k ↦ pullback (π 0) (WidePullback.base (fun k : Fin (n + 1) ↦ π k.succ)) ⟶ V k)
      (pullback.fst _ _) (fun k ↦ pullback.snd _ _ ≫ WidePullback.π _ k))
    (fun k ↦ by
      induction k using Fin.cases with
      | zero => rfl
      | succ k =>
        simp only [Fin.cases_succ, Category.assoc, WidePullback.π_arrow]
        exact pullback.condition.symm)
  hom_inv_id := by
    apply WidePullback.hom_ext
    · intro k
      induction k using Fin.cases with
      | zero =>
        simp only [Category.assoc, Category.id_comp, WidePullback.lift_π, Fin.cases_zero,
          pullback.lift_fst]
      | succ k =>
        simp only [Category.assoc, Category.id_comp, WidePullback.lift_π, Fin.cases_succ,
          pullback.lift_snd_assoc]
    · simp only [Category.assoc, Category.id_comp, WidePullback.lift_base, pullback.lift_fst_assoc,
        WidePullback.π_arrow]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Category.id_comp, pullback.lift_fst, WidePullback.lift_π,
        Fin.cases_zero]
    · apply WidePullback.hom_ext
      · intro k
        simp only [Category.assoc, Category.id_comp, pullback.lift_snd, WidePullback.lift_π,
          Fin.cases_succ]
      · simp only [Category.assoc, Category.id_comp, pullback.lift_snd, WidePullback.lift_base,
          pullback.lift_fst_assoc]
        exact pullback.condition

/-- A wide pullback over a single object is that object. -/
def wpOne {U : C} (V : Fin 1 → C) (π : ∀ k, V k ⟶ U) : widePullback U V π ≅ V 0 where
  hom := WidePullback.π π 0
  inv := WidePullback.lift (π 0)
    (Fin.cases (motive := fun k ↦ V 0 ⟶ V k) (𝟙 _) (fun k ↦ k.elim0))
    (fun k ↦ by
      induction k using Fin.cases with
      | zero => exact Category.id_comp _
      | succ k => exact k.elim0)
  hom_inv_id := by
    apply WidePullback.hom_ext
    · intro k
      induction k using Fin.cases with
      | zero =>
        simp only [Category.assoc, Category.id_comp, WidePullback.lift_π, Fin.cases_zero,
          Category.comp_id]
      | succ k => exact k.elim0
    · simp only [Category.assoc, Category.id_comp, WidePullback.lift_base, WidePullback.π_arrow]
  inv_hom_id := WidePullback.lift_π _ _ _ _ _

lemma wp_mem_of_pb (Q : Set C) (hiso : ∀ {A B : C}, (A ≅ B) → B ∈ Q → A ∈ Q)
    (hpb : ∀ {A B U : C} (f : A ⟶ U) (g : B ⟶ U), A ∈ Q → B ∈ Q → U ∈ Q → pullback f g ∈ Q) :
    ∀ {n : ℕ} {U : C} (V : Fin (n + 1) → C) (π : ∀ k, V k ⟶ U),
      U ∈ Q → (∀ k, V k ∈ Q) → widePullback U V π ∈ Q := by
  intro n
  induction n with
  | zero => exact fun V π _ hV ↦ hiso (wpOne V π) (hV 0)
  | succ n ih =>
    intro U V π hU hV
    exact hiso (wpSplit V π) (hpb _ _ (hV 0) (ih _ _ hU fun k ↦ hV k.succ) hU)

end WideSplit

section Data

variable (X) in

/-- The étale `X`-schemes whose source is quasi-compact. -/
def qcObj : Set X.Etale := {V | CompactSpace V.left}

variable [IsLocallyNoetherian X]

/-- Étale schemes over a locally noetherian scheme are locally noetherian. Registered as an instance. -/
instance isLocallyNoetherian_left (V : X.Etale) : IsLocallyNoetherian V.left :=
  haveI : IsLocallyNoetherian ((Functor.fromPUnit X).obj V.right) := ‹IsLocallyNoetherian X›
  LocallyOfFiniteType.isLocallyNoetherian V.hom

lemma qcObj_of_iso {A B : X.Etale} (e : A ≅ B) (hB : B ∈ qcObj X) : A ∈ qcObj X := by
  have : CompactSpace B.left := hB
  have : IsIso e.inv.left := inferInstanceAs (IsIso ((MorphismProperty.Over.forget _ _ X ⋙
    Over.forget X).map e.inv))
  exact (e.inv.left.homeomorph).compactSpace

lemma qcObj_pullback {A B U : X.Etale} (f : A ⟶ U) (g : B ⟶ U) (hA : A ∈ qcObj X)
    (hB : B ∈ qcObj X) : pullback f g ∈ qcObj X := by
  have : CompactSpace A.left := hA
  have : CompactSpace B.left := hB
  have : IsNoetherian A.left := ⟨⟩
  let e := PreservesPullback.iso (etaleToScheme X) f g
  have : CompactSpace ↥(pullback ((etaleToScheme X).map f) ((etaleToScheme X).map g)) :=
    (inferInstance : CompactSpace ↥(Limits.pullback (f.left : A.left ⟶ U.left) g.left))
  exact (e.hom.homeomorph).symm.compactSpace

variable [IsSepClosed Ω]

omit [IsLocallyNoetherian X] in
lemma jointly_etalePt {U : X.Etale} (R : Sieve U) (hR : R ∈ Scheme.smallEtaleTopology X U)
    (u : (etalePt P).obj U) :
    ∃ (W : X.Etale) (f : W ⟶ U), R f ∧ ∃ w, (etalePt P).map f w = u := by
  obtain ⟨𝒰, h, hw, le⟩ := (Scheme.mem_smallGrothendieckTopology _ _).1 hR
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq (u.1 (default : Spec (.of Ω)))
  have : Etale (𝒰.f i) := 𝒰.map_prop i
  obtain ⟨l, hl₁, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (𝒰.f i) u.1 y hy
  have hover : 𝒰.f i ≫ U.hom = 𝒰.X i ↘ X := HomIsOver.comp_over (f := 𝒰.f i) (S := X)
  refine ⟨(𝒰.X i).asOverProp X (hw i), (𝒰.f i).asOverProp X, le _ _ (Presieve.ofArrows.mk i),
    ⟨l, ?_⟩, Subtype.ext ?_⟩
  · change l ≫ (𝒰.X i ↘ X) ∈ P
    rw [← hover, ← Category.assoc, hl₁]
    exact u.2
  · exact hl₁

omit [IsSepClosed Ω] in
lemma refine_etale (U : X.Etale) (hU : U ∈ qcObj X) (R : Sieve U)
    (hR : R ∈ Scheme.smallEtaleTopology X U) :
    ∃ (ι : Type (u + 1)) (_ : Finite ι) (W : ι → X.Etale) (f : ∀ i, W i ⟶ U),
      (∀ i, W i ∈ qcObj X) ∧ (∀ i, R (f i)) ∧
        Sieve.ofArrows W f ∈ Scheme.smallEtaleTopology X U := by
  have : CompactSpace U.left := hU
  obtain ⟨𝒰, h, hw, le⟩ := (Scheme.mem_smallGrothendieckTopology _ _).1 hR
  have : QuasiCompactCover 𝒰.toPreZeroHypercover := QuasiCompactCover.of_isOpenMap fun i ↦ by
    have : Etale (𝒰.f i) := 𝒰.map_prop i
    exact (𝒰.f i).isOpenMap
  obtain ⟨n, a, V, hV, hcov⟩ := QuasiCompactCover.exists_isAffineOpen_of_isCompact
    𝒰.toPreZeroHypercover (U := ⊤) isCompact_univ
  have hover : ∀ j, 𝒰.f j ≫ U.hom = 𝒰.X j ↘ X := fun j ↦
    HomIsOver.comp_over (f := 𝒰.f j) (S := X)
  let Wobj : ULift.{u + 1} (Fin n) → X.Etale := fun i ↦
    haveI : Etale (𝒰.X (a i.down) ↘ X) := hw _
    Scheme.Etale.mk ((V i.down).ι ≫ (𝒰.X (a i.down) ↘ X))
  let g : ∀ i, Wobj i ⟶ (𝒰.X (a i.down)).asOverProp X (hw _) := fun i ↦
    MorphismProperty.Over.homMk (V i.down).ι rfl trivial
  let fmor : ∀ i, Wobj i ⟶ U := fun i ↦ g i ≫ (𝒰.f (a i.down)).asOverProp X
  refine ⟨ULift (Fin n), inferInstance, Wobj, fmor, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · exact isCompact_iff_compactSpace.mp (hV i.down).isCompact
  · exact R.downward_closed (le _ _ (Presieve.ofArrows.mk (a i.down))) (g i)
  · refine mem_smallEtaleTopology_of_jointly_surjective _ Wobj fmor
      (fun i ↦ Sieve.ofArrows_mk _ _ i) ?_
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx : x ∈ ⋃ i, 𝒰.f (a i) '' ↑(V i) := by
      rw [hcov]; trivial
    obtain ⟨i, y, hy, rfl⟩ : ∃ i, ∃ y ∈ V i, 𝒰.f (a i) y = x := by simpa using hx
    obtain ⟨z, rfl⟩ : y ∈ Set.range (V i).ι := by rw [Scheme.Opens.range_ι]; exact hy
    exact Set.mem_iUnion.2 ⟨⟨i⟩, z, rfl⟩

theorem pointData_etale :
    Cech.PointData (etalePt P) (qcObj X) (Scheme.smallEtaleTopology X) where
  jointly R hR u := jointly_etalePt R hR u
  pb_lift f g a b hab := by
    obtain ⟨z, h1, h2⟩ := exists_lift_pb f g a.1 b.1 (congr_arg Subtype.val hab)
    refine ⟨⟨z, ?_⟩, Subtype.ext h1, Subtype.ext h2⟩
    rw [← MorphismProperty.Over.w (pullback.fst f g), ← Category.assoc, h1]
    exact a.2
  pb_mem f g hA hB _ := qcObj_pullback f g hA hB
  wp_lift V π t ht := by
    obtain ⟨x, hx⟩ := exists_lift_wp V π (fun k ↦ (t k).1)
      (fun k ↦ congr_arg Subtype.val (ht k 0))
    refine ⟨⟨x, ?_⟩, fun k ↦ Subtype.ext (hx k)⟩
    rw [← MorphismProperty.Over.w (WidePullback.π π 0), ← Category.assoc, hx 0]
    exact (t 0).2
  wp_ext V π x y h := Subtype.ext (hom_ext_wp V π x.1 y.1 fun k ↦ congr_arg Subtype.val (h k))
  wp_mem := wp_mem_of_pb (qcObj X) (fun e hB ↦ qcObj_of_iso e hB)
    (fun f g hA hB _ ↦ qcObj_pullback f g hA hB)
  refine := refine_etale

omit [IsLocallyNoetherian X] in

theorem pointData_etale_all :
    Cech.PointData (etalePt P) (∅ : Set X.Etale) (Scheme.smallEtaleTopology X) where
  jointly R hR u := jointly_etalePt R hR u
  pb_lift f g a b hab := by
    obtain ⟨z, h1, h2⟩ := exists_lift_pb f g a.1 b.1 (congr_arg Subtype.val hab)
    refine ⟨⟨z, ?_⟩, Subtype.ext h1, Subtype.ext h2⟩
    rw [← MorphismProperty.Over.w (pullback.fst f g), ← Category.assoc, h1]
    exact a.2
  pb_mem _ _ h := h.elim
  wp_lift V π t ht := by
    obtain ⟨x, hx⟩ := exists_lift_wp V π (fun k ↦ (t k).1)
      (fun k ↦ congr_arg Subtype.val (ht k 0))
    refine ⟨⟨x, ?_⟩, fun k ↦ Subtype.ext (hx k)⟩
    rw [← MorphismProperty.Over.w (WidePullback.π π 0), ← Category.assoc, hx 0]
    exact (t 0).2
  wp_ext V π x y h := Subtype.ext (hom_ext_wp V π x.1 y.1 fun k ↦ congr_arg Subtype.val (h k))
  wp_mem _ _ h := h.elim
  refine _ h := h.elim

end Data

end WeilConjectures.Etale


