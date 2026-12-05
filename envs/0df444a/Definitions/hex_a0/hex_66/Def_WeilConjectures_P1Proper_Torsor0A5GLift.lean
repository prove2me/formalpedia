-- Prove2me | Definitions.hex_a0.hex_66.Def_WeilConjectures_P1Proper_Torsor0A5GLift
-- name    : WeilConjectures_P1Proper_Torsor0A5GLift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:45:46.971915+00:00
-- url     : https://prove2.me/theorems/a0662bb6-7057-57bb-80aa-494e570e6562
-- title:
--   Lifting the group action of a torsor on the closed fibre
-- statement:
--   Let $p:E\to X$ be finite étale with $e:E\times_XX_0\simeq Q$ for a finite étale $M$-torsor $Q$ on the closed fibre $X_0$. By full faithfulness of restriction to $X_0$, each $m\in M$ lifts to an $X$-endomorphism `liftAct m` of $E$ restricting to the action of $m$ on $Q$ (`resHom_liftAct`).
-- source:
--   Stacks Project, Tags 0A48 and 0A5G; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f9.hex_aa.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCovers
import Definitions.hex_6b.hex_40.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCoversComplement
import Definitions.hex_40.hex_42.Def_WeilConjectures_P1Proper_Torsor0A5GBasic
import Theorems.hex_07.hex_d1.Thm_AlgebraicGeometry_isOpenImmersion_and_isClosedImmersion_of_comp_eq_id

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Lifting the group action of a torsor on the closed fibre -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper.Torsor0A5G

open FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u v

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) [IsProper f]
  {M : Type v} [AddCommGroup M]
  {E : Scheme.{u}} (p : E ⟶ X) [IsFinite p] [AlgebraicGeometry.Etale p]
  (Q : FEtTorsor (fibre f) M) (e : pullback p (fibreι f) ≅ Q.E)
  (he : e.hom ≫ Q.p = fibreMap f p)

include he in
lemma inv_fibreMap : e.inv ≫ fibreMap f p = Q.p := by
  rw [← he, Iso.inv_hom_id_assoc]

include he in
lemma conj_over (m : M) : (e.hom ≫ Q.act m ≫ e.inv) ≫ fibreMap f p = fibreMap f p := by
  simp [inv_fibreMap f p Q e he, he]

def liftAct (m : M) : E ⟶ E :=
  ((resEquiv f p p).symm ⟨e.hom ≫ Q.act m ≫ e.inv, conj_over f p Q e he m⟩).1

@[reassoc (attr := simp)]
lemma liftAct_p (m : M) : liftAct f p Q e he m ≫ p = p :=
  ((resEquiv f p p).symm ⟨_, conj_over f p Q e he m⟩).2

lemma resHom_liftAct (m : M) :
    resHom f p p ⟨liftAct f p Q e he m, liftAct_p f p Q e he m⟩ =
      ⟨e.hom ≫ Q.act m ≫ e.inv, conj_over f p Q e he m⟩ :=
  (resEquiv f p p).apply_symm_apply _

@[reassoc]
lemma resHom_liftAct_hom (m : M) :
    (resHom f p p ⟨liftAct f p Q e he m, liftAct_p f p Q e he m⟩).1 ≫ e.hom =
      e.hom ≫ Q.act m := by
  rw [resHom_liftAct]; simp

lemma liftAct_zero : liftAct f p Q e he 0 = 𝟙 E := by
  have h := injective_resHom f p p (a₁ := ⟨liftAct f p Q e he 0, liftAct_p f p Q e he 0⟩)
    (a₂ := ⟨𝟙 E, by simp⟩) (by rw [resHom_liftAct, resHom_id]; simp [Q.act_zero])
  exact congrArg Subtype.val h

lemma liftAct_add (m n : M) :
    liftAct f p Q e he (m + n) = liftAct f p Q e he m ≫ liftAct f p Q e he n := by
  have h := injective_resHom f p p (a₁ := ⟨liftAct f p Q e he (m + n), liftAct_p f p Q e he _⟩)
    (a₂ := ⟨liftAct f p Q e he m ≫ liftAct f p Q e he n, by simp⟩) (by
      rw [resHom_comp f p p p ⟨_, liftAct_p f p Q e he m⟩ ⟨_, liftAct_p f p Q e he n⟩,
        resHom_liftAct, resHom_liftAct, resHom_liftAct]
      simp [Q.act_add])
  exact congrArg Subtype.val h

lemma comp_liftAct_eq {T : Scheme.{u}} (y₀ : T ⟶ pullback p (fibreι f)) (m : M)
    (h : y₀ ≫ pullback.fst p (fibreι f) ≫ liftAct f p Q e he m =
      y₀ ≫ pullback.fst p (fibreι f)) :
    (y₀ ≫ e.hom) ≫ Q.act m = y₀ ≫ e.hom := by
  rw [Category.assoc, ← resHom_liftAct_hom f p Q e he m, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, resHom_fst, h]
  · rw [Category.assoc]
    exact congrArg (y₀ ≫ ·) (resHom f p p ⟨_, liftAct_p f p Q e he m⟩).2

abbrev Γ (m : M) : E ⟶ pullback p p :=
  pullback.lift (𝟙 E) (liftAct f p Q e he m) (by simp)

lemma Γ_fst (m : M) : Γ f p Q e he m ≫ pullback.fst p p = 𝟙 E := by simp

lemma isOpenImmersion_Γ (m : M) : IsOpenImmersion (Γ f p Q e he m) :=
  (isOpenImmersion_and_isClosedImmersion_of_comp_eq_id (pullback.fst p p) _
    (Γ_fst f p Q e he m)).1

lemma isClosedImmersion_Γ (m : M) : IsClosedImmersion (Γ f p Q e he m) :=
  (isOpenImmersion_and_isClosedImmersion_of_comp_eq_id (pullback.fst p p) _
    (Γ_fst f p Q e he m)).2

lemma isClopen_range_Γ (m : M) : IsClopen (Set.range (Γ f p Q e he m).base) := by
  have := isOpenImmersion_Γ f p Q e he m
  have := isClosedImmersion_Γ f p Q e he m
  exact ⟨(Γ f p Q e he m).isClosedEmbedding.isClosed_range,
    (Γ f p Q e he m).isOpenEmbedding.isOpen_range⟩

include he in
theorem free_lift (T : Scheme.{u}) (hT : Nonempty T) (x : T ⟶ E) (m : M)
    (hx : x ≫ liftAct f p Q e he m = x) : m = 0 := by
  have := isClosedImmersion_Γ f p Q e he 0
  have hci : IsClosedImmersion (pullback.fst (Γ f p Q e he m) (Γ f p Q e he 0)) :=
    MorphismProperty.pullback_fst _ _ this
  let g : pullback (Γ f p Q e he m) (Γ f p Q e he 0) ⟶ Spec (CommRingCat.of A) :=
    pullback.fst _ _ ≫ p ≫ f
  have hx' : x ≫ Γ f p Q e he m = x ≫ Γ f p Q e he 0 := by
    apply pullback.hom_ext
    · simp
    · simp [hx, liftAct_zero]
  have hne : (Set.univ : Set ↥(pullback (Γ f p Q e he m) (Γ f p Q e he 0))).Nonempty :=
    ⟨(pullback.lift x x hx') hT.some, trivial⟩
  obtain ⟨w, -⟩ := exists_fibre_mem g Set.univ isClosed_univ hne
  let t := ptOf w
  let y : Spec ((fibre g).residueField w) ⟶ E :=
    t ≫ fibreι g ≫ pullback.fst (Γ f p Q e he m) (Γ f p Q e he 0)
  have hc := pullback.condition (f := Γ f p Q e he m) (g := Γ f p Q e he 0)
  have hfs : pullback.fst (Γ f p Q e he m) (Γ f p Q e he 0) =
      pullback.snd (Γ f p Q e he m) (Γ f p Q e he 0) := by
    simpa using hc =≫ pullback.fst p p
  have hy : y ≫ liftAct f p Q e he m = y := by
    have h2 := hc =≫ pullback.snd p p
    simp only [Category.assoc, pullback.lift_snd, liftAct_zero, Category.comp_id] at h2
    simp only [y, Category.assoc, h2, ← hfs]
  let k := t ≫ pullback.snd g (ικ A)
  have hk : y ≫ p ≫ f = k ≫ ικ A := by
    simp only [y, k, Category.assoc, ← pullback.condition]
    rfl
  let y₀ := liftFibre f p y k hk
  apply Q.free _ inferInstance (y₀ ≫ e.hom) m
  apply comp_liftAct_eq f p Q e he
  simp [y₀, hy]

theorem iUnion_range_Γ [Finite M] : ⋃ m, Set.range (Γ f p Q e he m).base = Set.univ := by
  by_contra hne
  have hC : IsClosed (⋃ m, Set.range (Γ f p Q e he m).base)ᶜ :=
    (isOpen_iUnion fun m ↦ (isClopen_range_Γ f p Q e he m).2).isClosed_compl
  obtain ⟨w, hw⟩ := exists_fibre_mem (pullback.fst p p ≫ p ≫ f) _ hC (Set.nonempty_compl.2 hne)
  let t := ptOf w
  let z : Spec ((fibre (pullback.fst p p ≫ p ≫ f)).residueField w) ⟶ pullback p p :=
    t ≫ fibreι _
  let k := t ≫ pullback.snd (pullback.fst p p ≫ p ≫ f) (ικ A)
  have hk₁ : (z ≫ pullback.fst p p) ≫ p ≫ f = k ≫ ικ A := by
    simp only [z, k, Category.assoc, ← pullback.condition]
  have hk₂ : (z ≫ pullback.snd p p) ≫ p ≫ f = k ≫ ικ A := by
    rw [← hk₁]
    simp only [Category.assoc, pullback.condition_assoc]
  let y₁ := liftFibre f p _ k hk₁
  let y₂ := liftFibre f p _ k hk₂
  obtain ⟨m, hm⟩ := Q.trans _ inferInstance (y₁ ≫ e.hom) (y₂ ≫ e.hom) (by
    simp only [Category.assoc, he, y₁, y₂, liftFibre_snd]
    congr 1
    simp [pullback.condition])
  have h2 : y₂ = y₁ ≫ (resHom f p p ⟨_, liftAct_p f p Q e he m⟩).1 := by
    rw [← cancel_mono e.hom, hm, Category.assoc, Category.assoc, resHom_liftAct_hom]
  have h3 : z ≫ pullback.snd p p = z ≫ pullback.fst p p ≫ liftAct f p Q e he m := by
    have := h2 =≫ pullback.fst p (fibreι f)
    simpa [y₁, y₂, resHom_fst] using this
  have hz : z = (z ≫ pullback.fst p p) ≫ Γ f p Q e he m := by
    apply pullback.hom_ext
    · simp
    · simp [h3]
  apply hw
  obtain ⟨t₀⟩ : Nonempty (Spec ((fibre (pullback.fst p p ≫ p ≫ f)).residueField w)) :=
    inferInstance
  refine Set.mem_iUnion.2 ⟨m, (z ≫ pullback.fst p p).base t₀, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← hz]
  change (fibreι _) ((ptOf w) t₀) = _
  rw [ptOf_base]

theorem trans_lift [Finite M] (T : Scheme.{u}) (hT : ConnectedSpace T) (x y : T ⟶ E)
    (hxy : x ≫ p = y ≫ p) : ∃ m, y = x ≫ liftAct f p Q e he m := by
  let xy := pullback.lift x y hxy
  obtain ⟨t₀⟩ := hT.toNonempty
  obtain ⟨m, hm⟩ : ∃ m, xy.base t₀ ∈ Set.range (Γ f p Q e he m).base :=
    Set.mem_iUnion.1 (by rw [iUnion_range_Γ]; trivial)
  have hpre : xy.base ⁻¹' Set.range (Γ f p Q e he m).base = Set.univ :=
    ((isClopen_range_Γ f p Q e he m).preimage xy.continuous).eq_univ ⟨t₀, hm⟩
  have hrange : Set.range xy.base ⊆ Set.range (Γ f p Q e he m).base := by
    rintro _ ⟨t, rfl⟩
    have : t ∈ xy.base ⁻¹' Set.range (Γ f p Q e he m).base := hpre ▸ Set.mem_univ t
    exact this
  have := isOpenImmersion_Γ f p Q e he m
  let v := IsOpenImmersion.lift (Γ f p Q e he m) xy hrange
  have hv : v ≫ Γ f p Q e he m = xy := IsOpenImmersion.lift_fac _ _ _
  have h1 : x = v := by simpa [xy] using (hv =≫ pullback.fst p p).symm
  refine ⟨m, ?_⟩
  rw [h1]
  simpa [xy] using (hv =≫ pullback.snd p p).symm

end WeilConjectures.P1Proper.Torsor0A5G


