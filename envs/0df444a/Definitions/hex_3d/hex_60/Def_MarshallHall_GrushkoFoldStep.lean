-- Prove2me | Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
-- name    : MarshallHall_GrushkoFoldStep
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:17:26.295146+00:00
-- url     : https://prove2.me/theorems/3d609330-9130-5a7f-8024-c87a4c3be6fe
-- title:
--   Grushko Fold Step
-- statement:
--   Definitions and structural lemmas for Grushko Fold Step, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl


set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
namespace MarshallHall
namespace GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
def foldSetoid (a b : V) : Setoid V :=
  Relation.EqvGen.setoid (fun x y => x = a ∧ y = b)
noncomputable instance foldQuotientFintype (a b : V) :
    Fintype (Quotient (foldSetoid a b)) := by
  classical
  exact Fintype.ofFinite _
def deletedEdge (E : Type v) (e₀ e₀' : E) :=
  {e : E // e ≠ e₀ ∧ e ≠ e₀'}
noncomputable instance deletedEdgeFintype (E : Type v) [Fintype E]
    (e₀ e₀' : E) : Fintype (deletedEdge E e₀ e₀') := by
  classical
  change Fintype {e : E // e ≠ e₀ ∧ e ≠ e₀'}
  infer_instance
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
abbrev AllArrow := Σ a b : V, (a ⟶ b)
noncomputable instance allArrowFintype : Fintype (AllArrow (V := V)) := by
  classical
  infer_instance
def allArrowOf {a b : V} (e : a ⟶ b) : AllArrow (V := V) := ⟨a, b, e⟩
def allArrowSource : AllArrow (V := V) → V
  | ⟨a, b, e⟩ => a
def allArrowTarget : AllArrow (V := V) → V
  | ⟨a, b, e⟩ => b
def allArrowHom (e : AllArrow (V := V)) :
    allArrowSource e ⟶ allArrowTarget e :=
  e.2.2
@[simp] theorem allArrowSource_of {a b : V} (e : a ⟶ b) :
    allArrowSource (allArrowOf e) = a :=
  rfl
@[simp] theorem allArrowTarget_of {a b : V} (e : a ⟶ b) :
    allArrowTarget (allArrowOf e) = b :=
  rfl
@[simp] theorem allArrowHom_of {a b : V} (e : a ⟶ b) :
    allArrowHom (allArrowOf e) = e :=
  rfl
def allArrowReverse : AllArrow (V := V) → AllArrow (V := V)
  | ⟨a, b, e⟩ => ⟨b, a, Quiver.reverse e⟩
@[simp] theorem allArrowOf_reverse {a b : V} (e : a ⟶ b) :
    allArrowOf (Quiver.reverse e) = allArrowReverse (allArrowOf e) :=
  rfl
@[simp] theorem allArrowSource_reverse (e : AllArrow (V := V)) :
    allArrowSource (allArrowReverse e) = allArrowTarget e := by
  cases e
  rfl
@[simp] theorem allArrowTarget_reverse (e : AllArrow (V := V)) :
    allArrowTarget (allArrowReverse e) = allArrowSource e := by
  cases e
  rfl
@[simp] theorem allArrowReverse_reverse (e : AllArrow (V := V)) :
    allArrowReverse (allArrowReverse e) = e := by
  cases e
  simp only [allArrowReverse, Quiver.reverse_reverse]
theorem allArrowReverse_injective : Function.Injective
    (allArrowReverse (V := V)) := by
  intro e₁ e₂ h
  simpa using congrArg (allArrowReverse (V := V)) h
def foldVertex (a b : V) := Quotient (foldSetoid a b)
noncomputable instance foldVertexFintype (a b : V) : Fintype (foldVertex a b) := by
  change Fintype (Quotient (foldSetoid a b))
  infer_instance
noncomputable def foldCode (a b v : V) : Option (deletedEdge V a b) := by
  classical
  exact if h : v = a ∨ v = b then none
    else some ⟨v, fun hva => h (Or.inl hva), fun hvb => h (Or.inr hvb)⟩
theorem foldCode_rel {a b x y : V} (hxy : x = a ∧ y = b) :
    foldCode a b x = foldCode a b y := by
  simp [foldCode, hxy.1, hxy.2]
theorem foldCode_eq_none_iff {a b v : V} :
    foldCode a b v = none ↔ v = a ∨ v = b := by
  classical
  by_cases h : v = a ∨ v = b <;> simp [foldCode, h]
theorem foldCode_eq_some_iff {a b v : V} (e : deletedEdge V a b) :
    foldCode a b v = some e ↔ e.1 = v := by
  classical
  by_cases h : v = a ∨ v = b
  · rcases h with rfl | rfl
    · simp [foldCode, e.2.1]
    · simp [foldCode, e.2.2]
  · constructor
    · intro hev
      have hev' :
          (⟨v, fun hva => h (Or.inl hva), fun hvb => h (Or.inr hvb)⟩ :
            deletedEdge V a b) = e := by
        simp only [foldCode, dif_neg h] at hev
        exact Option.some.inj hev
      exact (congrArg Subtype.val hev').symm
    · intro hev
      have hve : v ≠ a ∧ v ≠ b := by
        constructor
        · intro hva
          exact h (Or.inl hva)
        · intro hvb
          exact h (Or.inr hvb)
      have hev' :
          (⟨v, hve.1, hve.2⟩ : deletedEdge V a b) = e := by
        apply Subtype.ext
        exact hev.symm
      simp only [foldCode, dif_neg h]
      exact congrArg (fun z : deletedEdge V a b => some z) hev'
noncomputable def foldCodeQuotient (a b : V) :
    foldVertex a b → Option (deletedEdge V a b) :=
  Quotient.lift (foldCode a b) (by
    intro x y hxy
    change Relation.EqvGen (fun p q : V => p = a ∧ q = b) x y at hxy
    induction hxy with
    | rel x y h => exact foldCode_rel h
    | refl x => rfl
    | symm x y h ih => exact ih.symm
    | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz)
@[simp] theorem foldCodeQuotient_mk (a b v : V) :
    foldCodeQuotient a b (Quotient.mk (foldSetoid a b) v) = foldCode a b v :=
  rfl
noncomputable def foldQuotientCodeEquiv {a b : V} (hab : a ≠ b) :
    foldVertex a b ≃ Option (deletedEdge V a b) := by
  classical
  apply Equiv.ofBijective (foldCodeQuotient a b)
  constructor
  · intro q r hqr
    revert hqr
    refine Quotient.inductionOn₂ q r ?_
    intro x y hqr
    have hcode : foldCode a b x = foldCode a b y := by
      simpa only [foldCodeQuotient_mk] using hqr
    by_cases hxnone : foldCode a b x = none
    · have hynone : foldCode a b y = none := by
        rw [← hcode, hxnone]
      have hx := (foldCode_eq_none_iff (a := a) (b := b) (v := x)).mp hxnone
      have hy := (foldCode_eq_none_iff (a := a) (b := b) (v := y)).mp hynone
      apply Quotient.sound
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)
      · exact Relation.EqvGen.refl _
    · cases hxe : foldCode a b x with
      | none => exact False.elim (hxnone hxe)
      | some e =>
          have hye : foldCode a b y = some e := by
            rw [← hcode, hxe]
          have hxval :=
            (foldCode_eq_some_iff (a := a) (b := b) (v := x) e).mp hxe
          have hyval :=
            (foldCode_eq_some_iff (a := a) (b := b) (v := y) e).mp hye
          have hxy : x = y := hxval.symm.trans hyval
          rw [hxy]
  · intro z
    cases z with
    | none =>
        refine ⟨Quotient.mk (foldSetoid a b) a, ?_⟩
        rw [foldCodeQuotient_mk]
        exact (foldCode_eq_none_iff (a := a) (b := b) (v := a)).mpr (Or.inl rfl)
    | some e =>
        refine ⟨Quotient.mk (foldSetoid a b) e.1, ?_⟩
        rw [foldCodeQuotient_mk]
        exact (foldCode_eq_some_iff (a := a) (b := b) (v := e.1) e).mpr rfl
abbrev FoldEdge (a b : V) (e₀ : AllArrow (V := V)) :=
  deletedEdge (AllArrow (V := V)) e₀ (allArrowReverse e₀)
def foldVertexMk {a b : V} (v : V) : foldVertex a b :=
  Quotient.mk (foldSetoid a b) v
def foldEdgeSource {a b : V} (e₀ : AllArrow (V := V))
    (e : FoldEdge a b e₀) : foldVertex a b :=
  foldVertexMk (a := a) (b := b) (allArrowSource e.1)
def foldEdgeTarget {a b : V} (e₀ : AllArrow (V := V))
    (e : FoldEdge a b e₀) : foldVertex a b :=
  foldVertexMk (a := a) (b := b) (allArrowTarget e.1)
@[reducible] def foldQuiver {a b : V} (e₀ : AllArrow (V := V)) :
    Quiver (foldVertex a b) where
  Hom x y := {e : FoldEdge a b e₀ //
    foldEdgeSource e₀ e = x ∧ foldEdgeTarget e₀ e = y}
noncomputable def foldQuiverHomFintype {a b : V}
    (e₀ : AllArrow (V := V)) (x y : foldVertex a b) :
    Fintype (@Quiver.Hom (foldVertex a b) (foldQuiver e₀) x y) := by
  classical
  change Fintype {e : FoldEdge a b e₀ //
    foldEdgeSource e₀ e = x ∧ foldEdgeTarget e₀ e = y}
  infer_instance
noncomputable instance foldAllArrowFintype {a b : V}
    (e₀ : AllArrow (V := V)) :
    Fintype (@AllArrow (foldVertex a b) (foldQuiver e₀)) := by
  letI : Fintype (foldVertex a b) := foldVertexFintype a b
  letI : Quiver (foldVertex a b) := foldQuiver e₀
  letI (x y : foldVertex a b) : Fintype (x ⟶ y) := by
    exact foldQuiverHomFintype e₀ x y
  exact allArrowFintype
def foldAllArrowToAllArrow {a b : V} (e₀ : AllArrow (V := V)) :
    @AllArrow (foldVertex a b) (foldQuiver e₀) → AllArrow (V := V) :=
  fun e => e.2.2.1.1
def foldAllArrowToDeletedEdge {a b : V} (e₀ : AllArrow (V := V)) :
    @AllArrow (foldVertex a b) (foldQuiver e₀) →
      deletedEdge (AllArrow (V := V)) e₀ (allArrowReverse e₀) :=
  fun e => ⟨e.2.2.1.1, e.2.2.1.2.1, e.2.2.1.2.2⟩
def foldReverseArrow {a b : V} (e₀ : AllArrow (V := V)) {x y : foldVertex a b}
    (e : @Quiver.Hom (foldVertex a b) (foldQuiver e₀) x y) :
    @Quiver.Hom (foldVertex a b) (foldQuiver e₀) y x := by
  have he0 : allArrowReverse e.1.1 ≠ e₀ := by
    intro h
    apply e.1.2.2
    calc
      e.1.1 = allArrowReverse (allArrowReverse e.1.1) :=
        (allArrowReverse_reverse e.1.1).symm
      _ = allArrowReverse e₀ := congrArg (allArrowReverse (V := V)) h
  have her : allArrowReverse e.1.1 ≠ allArrowReverse e₀ := by
    intro h
    apply e.1.2.1
    simpa using congrArg (allArrowReverse (V := V)) h
  refine ⟨⟨allArrowReverse e.1.1, he0, her⟩, ?_, ?_⟩
  · change foldVertexMk (allArrowSource (allArrowReverse e.1.1)) = y
    rw [allArrowSource_reverse]
    exact e.2.2
  · change foldVertexMk (allArrowTarget (allArrowReverse e.1.1)) = x
    rw [allArrowTarget_reverse]
    exact e.2.1
def foldHasReverse {a b : V} (e₀ : AllArrow (V := V)) :
    @Quiver.HasInvolutiveReverse (foldVertex a b)
      (foldQuiver (V := V) (a := a) (b := b) e₀) :=
  @Quiver.HasInvolutiveReverse.mk
    (foldVertex a b)
    (foldQuiver (V := V) (a := a) (b := b) e₀)
    (@Quiver.HasReverse.mk
      (foldVertex a b)
      (foldQuiver (V := V) (a := a) (b := b) e₀)
      (fun {x y} e =>
        foldReverseArrow (V := V) (a := a) (b := b) e₀ e))
    (by
      intro x y e
      apply Subtype.ext
      apply Subtype.ext
      exact allArrowReverse_reverse e.1.1)
def allArrowLabel (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e : AllArrow (V := V)) : Sum G H :=
  L.label (allArrowHom e)
def foldLabelling (L : BinaryLabelling (G := G) (H := H) (V := V))
    {a b : V} (e₀ : AllArrow (V := V)) :
      @BinaryLabelling G H (foldVertex a b) _ _
      (foldQuiver (V := V) (a := a) (b := b) e₀)
      (foldHasReverse (a := a) (b := b) e₀) := by
  exact @BinaryLabelling.mk G H (foldVertex a b) _ _
    (foldQuiver (V := V) (a := a) (b := b) e₀)
    (foldHasReverse (a := a) (b := b) e₀)
    (fun {x y} e => allArrowLabel L e.1.1)
    (by
      intro x y e
      change L.label (Quiver.reverse (allArrowHom e.1.1)) =
        factorWordInv (L.label (allArrowHom e.1.1))
      exact L.reverse_label (allArrowHom e.1.1))
def foldPathAvoid (e₀ : AllArrow (V := V)) :
    ∀ {x y : V}, @Quiver.Path V _ x y → Prop
  | _, _, Path.nil => True
  | _, _, Path.cons p e =>
      foldPathAvoid e₀ p ∧ allArrowOf e ≠ e₀ ∧
        allArrowOf e ≠ allArrowReverse e₀
def foldOrdinaryEdge {a b : V} (e₀ : AllArrow (V := V))
    {x y : V} (e : x ⟶ y) (he₀ : allArrowOf e ≠ e₀)
    (her : allArrowOf e ≠ allArrowReverse e₀) :
    @Quiver.Hom (foldVertex a b) (foldQuiver e₀)
      (foldVertexMk (a := a) (b := b) x)
      (foldVertexMk (a := a) (b := b) y) :=
  ⟨⟨allArrowOf e, he₀, her⟩, rfl, rfl⟩
def foldOrdinaryPath {a b : V} (e₀ : AllArrow (V := V)) :
    ∀ {x y : V} (p : @Quiver.Path V _ x y),
      foldPathAvoid e₀ p →
        @Quiver.Path (foldVertex a b) (foldQuiver e₀)
          (foldVertexMk (a := a) (b := b) x)
          (foldVertexMk (a := a) (b := b) y)
  | _, _, Path.nil, _ =>
      @Quiver.Path.nil (foldVertex a b) (foldQuiver e₀) _
  | _, _, Path.cons p e, hp =>
      by
        have hp' : foldPathAvoid e₀ p ∧ allArrowOf e ≠ e₀ ∧
            allArrowOf e ≠ allArrowReverse e₀ := by
          simpa [foldPathAvoid] using hp
        exact @Quiver.Path.cons (foldVertex a b) (foldQuiver e₀)
          (foldVertexMk (a := a) (b := b) _) _
          (foldVertexMk (a := a) (b := b) _)
          (foldOrdinaryPath (a := a) (b := b) e₀ p hp'.1)
          (foldOrdinaryEdge (a := a) (b := b) e₀ e hp'.2.1 hp'.2.2)
theorem foldPathAvoid_comp (e₀ : AllArrow (V := V))
    {x y z : V} (p : @Quiver.Path V _ x y)
    (q : @Quiver.Path V _ y z) :
    foldPathAvoid e₀ (p.comp q) ↔
      foldPathAvoid e₀ p ∧ foldPathAvoid e₀ q := by
  induction q with
  | nil => simp [foldPathAvoid]
  | cons q e ih =>
      simp only [Path.comp_cons, foldPathAvoid, ih, and_assoc]
theorem foldPathAvoid_reverse (e₀ : AllArrow (V := V))
    {x y : V} (p : @Quiver.Path V _ x y) (hp : foldPathAvoid e₀ p) :
    foldPathAvoid e₀ p.reverse := by
  induction p with
  | nil => trivial
  | cons p e ih =>
      rw [Path.reverse, foldPathAvoid_comp]
      have hp' : foldPathAvoid e₀ p ∧ allArrowOf e ≠ e₀ ∧
          allArrowOf e ≠ allArrowReverse e₀ := by
        simpa [foldPathAvoid] using hp
      refine ⟨?_, ih hp'.1⟩
      have havoid : allArrowOf (Quiver.reverse e) ≠ e₀ ∧
          allArrowOf (Quiver.reverse e) ≠ allArrowReverse e₀ := by
        constructor
        · intro h
          apply hp'.2.2
          apply allArrowReverse_injective
          calc
            allArrowReverse (allArrowOf e) = allArrowOf (Quiver.reverse e) := by
              rw [allArrowOf_reverse]
            _ = e₀ := h
            _ = allArrowReverse (allArrowReverse e₀) :=
              (allArrowReverse_reverse e₀).symm
        · intro h
          apply hp'.2.1
          apply allArrowReverse_injective
          simpa only [allArrowOf_reverse] using h
      simpa only [Quiver.Hom.toPath, foldPathAvoid] using
        (show True ∧ allArrowOf (Quiver.reverse e) ≠ e₀ ∧
            allArrowOf (Quiver.reverse e) ≠ allArrowReverse e₀ from
          ⟨True.intro, havoid.1, havoid.2⟩)
def foldEdgePath {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a) {x y : V} (e : x ⟶ y)
    (q : @Quiver.Path V _ (allArrowTarget e₀) b)
    (hq : foldPathAvoid e₀ q) :
    @Quiver.Path (foldVertex a b) (foldQuiver e₀)
      (foldVertexMk (a := a) (b := b) x)
      (foldVertexMk (a := a) (b := b) y) := by
  classical
  by_cases h : allArrowOf e = e₀
  · have hs : x = allArrowSource e₀ := by
      exact congrArg allArrowSource h
    have ht : y = allArrowTarget e₀ := by
      exact congrArg allArrowTarget h
    have hident :
        foldVertexMk (a := a) (b := b) (allArrowSource e₀) =
          foldVertexMk (a := a) (b := b) b := by
      calc
        foldVertexMk (a := a) (b := b) (allArrowSource e₀) =
            foldVertexMk (a := a) (b := b) a := congrArg _ ha
        _ = foldVertexMk (a := a) (b := b) b := by
          exact Quotient.sound (Relation.EqvGen.rel a b ⟨rfl, rfl⟩)
    exact @Quiver.Path.cast (foldVertex a b) (foldQuiver e₀)
      (foldVertexMk (a := a) (b := b) b)
      (foldVertexMk (a := a) (b := b) (allArrowTarget e₀))
      (foldVertexMk (a := a) (b := b) x)
      (foldVertexMk (a := a) (b := b) y)
      (hident.symm.trans
        (congrArg (foldVertexMk (a := a) (b := b)) hs.symm))
      (congrArg (foldVertexMk (a := a) (b := b)) ht.symm)
      (foldOrdinaryPath (a := a) (b := b) e₀ q.reverse
        (foldPathAvoid_reverse e₀ q hq))
  · by_cases h' : allArrowOf e = allArrowReverse e₀
    · have hs : x = allArrowTarget e₀ := by
        exact congrArg allArrowSource h'
      have ht : y = allArrowSource e₀ := by
        exact congrArg allArrowTarget h'
      exact @Quiver.Path.cast (foldVertex a b) (foldQuiver e₀)
        (foldVertexMk (a := a) (b := b) (allArrowTarget e₀))
        (foldVertexMk (a := a) (b := b) b)
        (foldVertexMk (a := a) (b := b) x)
        (foldVertexMk (a := a) (b := b) y)
        (congrArg (foldVertexMk (a := a) (b := b)) hs.symm)
        ((by
          have hident :
              foldVertexMk (a := a) (b := b) (allArrowSource e₀) =
                foldVertexMk (a := a) (b := b) b := by
            calc
              foldVertexMk (a := a) (b := b) (allArrowSource e₀) =
                  foldVertexMk (a := a) (b := b) a := congrArg _ ha
              _ = foldVertexMk (a := a) (b := b) b := by
                exact Quotient.sound (Relation.EqvGen.rel a b ⟨rfl, rfl⟩)
          exact hident.symm.trans
            (congrArg (foldVertexMk (a := a) (b := b)) ht.symm)))
        (foldOrdinaryPath (a := a) (b := b) e₀ q hq)
    · exact @Quiver.Hom.toPath (foldVertex a b) (foldQuiver e₀) _ _
        (foldOrdinaryEdge (a := a) (b := b) e₀ e h h')
def foldMapPath {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path V _ (allArrowTarget e₀) b)
    (hq : foldPathAvoid e₀ q) :
    ∀ {x y : V}, @Quiver.Path V _ x y →
      @Quiver.Path (foldVertex a b) (foldQuiver e₀)
        (foldVertexMk (a := a) (b := b) x)
        (foldVertexMk (a := a) (b := b) y)
  | _, _, Path.nil =>
      @Quiver.Path.nil (foldVertex a b) (foldQuiver e₀) _
  | _, _, Path.cons p e =>
      @Quiver.Path.comp (foldVertex a b) (foldQuiver e₀) _ _ _
        (foldMapPath e₀ ha q hq p)
        (foldEdgePath e₀ ha e q hq)
def foldSymmArrowPath {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path V _ (allArrowTarget e₀) b)
    (hq : foldPathAvoid e₀ q) {x y : V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V _)
      x y) :
    @Quiver.Path (Symmetrify (foldVertex a b))
      (@Quiver.symmetrifyQuiver (foldVertex a b) (foldQuiver e₀))
      (foldVertexMk (a := a) (b := b) x)
      (foldVertexMk (a := a) (b := b) y) := by
  cases e with
  | inl f =>
      exact @Prefunctor.mapPath (foldVertex a b) (foldQuiver e₀)
        (Symmetrify (foldVertex a b))
        (@Quiver.symmetrifyQuiver (foldVertex a b) (foldQuiver e₀))
        (@Quiver.Symmetrify.of (foldVertex a b) (foldQuiver e₀)) _ _
        (foldEdgePath e₀ ha f q hq)
  | inr f =>
      exact @Quiver.Path.reverse (Symmetrify (foldVertex a b))
        (@Quiver.symmetrifyQuiver (foldVertex a b) (foldQuiver e₀))
        inferInstance _ _
        (@Prefunctor.mapPath (foldVertex a b) (foldQuiver e₀)
          (Symmetrify (foldVertex a b))
          (@Quiver.symmetrifyQuiver (foldVertex a b) (foldQuiver e₀))
          (@Quiver.Symmetrify.of (foldVertex a b) (foldQuiver e₀)) _ _
          (foldEdgePath e₀ ha f q hq))
def foldSymmPath {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path V _ (allArrowTarget e₀) b)
    (hq : foldPathAvoid e₀ q) :
    ∀ {x y : V},
      @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y →
      @Quiver.Path (Symmetrify (foldVertex a b))
        (@Quiver.symmetrifyQuiver (foldVertex a b) (foldQuiver e₀))
        (foldVertexMk (a := a) (b := b) x)
        (foldVertexMk (a := a) (b := b) y)
  | _, _, Path.nil =>
      @Quiver.Path.nil (Symmetrify (foldVertex a b))
        (@Quiver.symmetrifyQuiver (foldVertex a b) (foldQuiver e₀)) _
  | _, _, Path.cons p e =>
      @Quiver.Path.comp (Symmetrify (foldVertex a b))
        (@Quiver.symmetrifyQuiver (foldVertex a b) (foldQuiver e₀)) _ _ _
        (foldSymmPath e₀ ha q hq p)
        (foldSymmArrowPath e₀ ha q hq e)
termination_by _ _ p => p.length
def symmAllArrow {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y) :
    AllArrow (V := V) :=
  match e with
  | Sum.inl f => allArrowOf f
  | Sum.inr f => allArrowOf f
@[simp] theorem symmAllArrow_inl {x y : Symmetrify V} (f : x ⟶ y) :
    symmAllArrow (Sum.inl f) = allArrowOf f :=
  rfl
@[simp] theorem symmAllArrow_inr {x y : Symmetrify V} (f : y ⟶ x) :
    symmAllArrow (Sum.inr f) = allArrowOf f :=
  rfl
@[simp] theorem symmAllArrow_reverse {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y) :
    symmAllArrow (Quiver.reverse e) = symmAllArrow e := by
  cases e <;> rfl
@[reducible] def symmOrientedArrow {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y) :
    AllArrow (V := V) :=
  match e with
  | Sum.inl f => allArrowOf f
  | Sum.inr f => allArrowReverse (allArrowOf f)
@[simp] theorem symmOrientedArrow_source {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y) :
    allArrowSource (symmOrientedArrow e) = (show V from x) := by
  cases e <;> rfl
@[simp] theorem symmOrientedArrow_target {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y) :
    allArrowTarget (symmOrientedArrow e) = (show V from y) := by
  cases e <;> rfl
def foldSymmPathAvoid (e₀ : AllArrow (V := V)) :
    ∀ {x y : Symmetrify V},
      @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y → Prop
  | _, _, Path.nil => True
  | _, _, Path.cons p e =>
      foldSymmPathAvoid e₀ p ∧ symmAllArrow e ≠ e₀ ∧
        symmAllArrow e ≠ allArrowReverse e₀
def symmPathEdges {a : Symmetrify V} :
    ∀ {b : Symmetrify V},
      @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a b →
        List (AllArrow (V := V))
  | _, Path.nil => []
  | _, Path.cons p e => symmPathEdges p ++ [symmAllArrow e]
@[simp] theorem symmPathEdges_nil {a : Symmetrify V} :
    symmPathEdges (qV := qV)
      (@Quiver.Path.nil (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a) = [] :=
  rfl
@[simp] theorem symmPathEdges_toPath {a b : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a b) :
    symmPathEdges (qV := qV) e.toPath = [symmAllArrow e] := by
  rfl
def GeometricallySimple {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a b) : Prop :=
  (symmPathEdges (qV := qV) p).Pairwise (fun e f =>
    e ≠ f ∧ e ≠ allArrowReverse f)
def foldSymmOrdinaryArrowPath {a b : V} (e₀ : AllArrow (V := V))
    {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y)
    (he₀ : symmAllArrow e ≠ e₀)
    (her : symmAllArrow e ≠ allArrowReverse e₀) :
    @Quiver.Path (foldVertex a b) (foldQuiver e₀)
      (foldVertexMk (a := a) (b := b) x)
      (foldVertexMk (a := a) (b := b) y) := by
  cases e with
  | inl f =>
      exact @Quiver.Hom.toPath (foldVertex a b) (foldQuiver e₀) _ _
        (foldOrdinaryEdge (a := a) (b := b) e₀ f he₀ her)
  | inr f =>
      exact @Quiver.Path.reverse (foldVertex a b) (foldQuiver e₀)
        (foldHasReverse e₀).toHasReverse _ _
        (@Quiver.Hom.toPath (foldVertex a b) (foldQuiver e₀) _ _
          (foldOrdinaryEdge (a := a) (b := b) e₀ f he₀ her))
def foldSymmOrdinaryPath {a b : V} (e₀ : AllArrow (V := V)) :
    ∀ {x y : Symmetrify V}
      (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y),
      foldSymmPathAvoid e₀ p →
        @Quiver.Path (foldVertex a b) (foldQuiver e₀)
          (foldVertexMk (a := a) (b := b) x)
          (foldVertexMk (a := a) (b := b) y)
  | _, _, Path.nil, _ =>
      @Quiver.Path.nil (foldVertex a b) (foldQuiver e₀) _
  | _, _, Path.cons p e, hp =>
      by
        have hp' : foldSymmPathAvoid e₀ p ∧ symmAllArrow e ≠ e₀ ∧
            symmAllArrow e ≠ allArrowReverse e₀ := by
          simpa [foldSymmPathAvoid] using hp
        exact @Quiver.Path.comp (foldVertex a b) (foldQuiver e₀) _ _ _
          (foldSymmOrdinaryPath e₀ p hp'.1)
          (foldSymmOrdinaryArrowPath e₀ e hp'.2.1 hp'.2.2)
theorem foldSymmPathAvoid_comp (e₀ : AllArrow (V := V))
    {x y z : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y)
    (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) y z) :
    foldSymmPathAvoid e₀ (p.comp q) ↔
      foldSymmPathAvoid e₀ p ∧ foldSymmPathAvoid e₀ q := by
  induction q with
  | nil =>
      rw [Path.comp_nil]
      constructor
      · intro hp
        exact ⟨hp, by simp [foldSymmPathAvoid]⟩
      · rintro ⟨hp, _⟩
        exact hp
  | cons q e ih =>
      simp only [Path.comp_cons, foldSymmPathAvoid, ih, and_assoc]
theorem foldSymmPathAvoid_reverse (e₀ : AllArrow (V := V))
    {x y : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y)
    (hp : foldSymmPathAvoid e₀ p) :
    foldSymmPathAvoid e₀ p.reverse := by
  induction p with
  | nil => trivial
  | cons p e ih =>
      rw [Path.reverse, foldSymmPathAvoid_comp]
      have hp' : foldSymmPathAvoid e₀ p ∧ symmAllArrow e ≠ e₀ ∧
          symmAllArrow e ≠ allArrowReverse e₀ := by
        simpa [foldSymmPathAvoid] using hp
      refine ⟨?_, ih hp'.1⟩
      simpa only [Quiver.Hom.toPath, foldSymmPathAvoid,
        symmAllArrow_reverse] using
        (show True ∧ symmAllArrow e ≠ e₀ ∧
            symmAllArrow e ≠ allArrowReverse e₀ from
          ⟨True.intro, hp'.2.1, hp'.2.2⟩)
def foldSymmEdgePath {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y)
    (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
      ((@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀))
      ((@Quiver.Symmetrify.of V qV).obj b))
  (hq : foldSymmPathAvoid e₀ q) :
    @Quiver.Path (foldVertex a b) (foldQuiver e₀)
      (foldVertexMk (a := a) (b := b) x)
      (foldVertexMk (a := a) (b := b) y) := by
  classical
  cases e with
  | inl f =>
      by_cases h : allArrowOf f = e₀
      · have hs : (show V from x) = allArrowSource e₀ := by
          exact congrArg allArrowSource h
        have ht : (show V from y) = allArrowTarget e₀ := by
          exact congrArg allArrowTarget h
        have hident :
            foldVertexMk (a := a) (b := b) (allArrowSource e₀) =
              foldVertexMk (a := a) (b := b) b := by
          calc
            foldVertexMk (a := a) (b := b) (allArrowSource e₀) =
                foldVertexMk (a := a) (b := b) a := congrArg _ ha
            _ = foldVertexMk (a := a) (b := b) b := by
              exact Quotient.sound (Relation.EqvGen.rel a b ⟨rfl, rfl⟩)
        exact @Quiver.Path.cast (foldVertex a b) (foldQuiver e₀)
          (foldVertexMk (a := a) (b := b) b)
          (foldVertexMk (a := a) (b := b) (allArrowTarget e₀))
          (foldVertexMk (a := a) (b := b) x)
          (foldVertexMk (a := a) (b := b) y)
          (hident.symm.trans
            (congrArg (foldVertexMk (a := a) (b := b)) hs.symm))
          (congrArg (foldVertexMk (a := a) (b := b)) ht.symm)
          (foldSymmOrdinaryPath (a := a) (b := b) e₀ q.reverse
            (foldSymmPathAvoid_reverse e₀ q hq))
      · by_cases h' : allArrowOf f = allArrowReverse e₀
        · have hs : (show V from x) = allArrowTarget e₀ := by
            exact congrArg allArrowSource h'
          have ht : (show V from y) = allArrowSource e₀ := by
            exact congrArg allArrowTarget h'
          exact @Quiver.Path.cast (foldVertex a b) (foldQuiver e₀)
            (foldVertexMk (a := a) (b := b) (allArrowTarget e₀))
            (foldVertexMk (a := a) (b := b) b)
            (foldVertexMk (a := a) (b := b) x)
            (foldVertexMk (a := a) (b := b) y)
            (congrArg (foldVertexMk (a := a) (b := b)) hs.symm)
            ((by
              have hident :
                  foldVertexMk (a := a) (b := b) (allArrowSource e₀) =
                    foldVertexMk (a := a) (b := b) b := by
                calc
                  foldVertexMk (a := a) (b := b) (allArrowSource e₀) =
                      foldVertexMk (a := a) (b := b) a := congrArg _ ha
                  _ = foldVertexMk (a := a) (b := b) b := by
                    exact Quotient.sound (Relation.EqvGen.rel a b ⟨rfl, rfl⟩)
              exact hident.symm.trans
                (congrArg (foldVertexMk (a := a) (b := b)) ht.symm)))
            (foldSymmOrdinaryPath (a := a) (b := b) e₀ q hq)
        · exact foldSymmOrdinaryArrowPath e₀ (Sum.inl f) h h'
  | inr f =>
      by_cases h : allArrowOf f = e₀
      · have hs : (show V from x) = allArrowTarget e₀ := by
          exact congrArg allArrowTarget h
        have ht : (show V from y) = allArrowSource e₀ := by
          exact congrArg allArrowSource h
        exact @Quiver.Path.cast (foldVertex a b) (foldQuiver e₀)
          (foldVertexMk (a := a) (b := b) (allArrowTarget e₀))
          (foldVertexMk (a := a) (b := b) b)
          (foldVertexMk (a := a) (b := b) x)
          (foldVertexMk (a := a) (b := b) y)
          (congrArg (foldVertexMk (a := a) (b := b)) hs.symm)
          ((by
            have hident :
                foldVertexMk (a := a) (b := b) (allArrowSource e₀) =
                  foldVertexMk (a := a) (b := b) b := by
              calc
                foldVertexMk (a := a) (b := b) (allArrowSource e₀) =
                    foldVertexMk (a := a) (b := b) a := congrArg _ ha
                _ = foldVertexMk (a := a) (b := b) b := by
                  exact Quotient.sound (Relation.EqvGen.rel a b ⟨rfl, rfl⟩)
            exact hident.symm.trans
              (congrArg (foldVertexMk (a := a) (b := b)) ht.symm)))
          (foldSymmOrdinaryPath (a := a) (b := b) e₀ q hq)
      · by_cases h' : allArrowOf f = allArrowReverse e₀
        · have hs : (show V from x) = allArrowSource e₀ := by
            exact congrArg allArrowTarget h'
          have ht : (show V from y) = allArrowTarget e₀ := by
            exact congrArg allArrowSource h'
          have hident :
              foldVertexMk (a := a) (b := b) (allArrowSource e₀) =
                foldVertexMk (a := a) (b := b) b := by
            calc
              foldVertexMk (a := a) (b := b) (allArrowSource e₀) =
                  foldVertexMk (a := a) (b := b) a := congrArg _ ha
              _ = foldVertexMk (a := a) (b := b) b := by
                exact Quotient.sound (Relation.EqvGen.rel a b ⟨rfl, rfl⟩)
          exact @Quiver.Path.cast (foldVertex a b) (foldQuiver e₀)
            (foldVertexMk (a := a) (b := b) b)
            (foldVertexMk (a := a) (b := b) (allArrowTarget e₀))
            (foldVertexMk (a := a) (b := b) x)
            (foldVertexMk (a := a) (b := b) y)
            (hident.symm.trans
              (congrArg (foldVertexMk (a := a) (b := b)) hs.symm))
            (congrArg (foldVertexMk (a := a) (b := b)) ht.symm)
            (foldSymmOrdinaryPath (a := a) (b := b) e₀ q.reverse
              (foldSymmPathAvoid_reverse e₀ q hq))
        · exact foldSymmOrdinaryArrowPath e₀ (Sum.inr f) h h'
def foldSymmMapPath {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
      ((@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀))
      ((@Quiver.Symmetrify.of V qV).obj b))
    (hq : foldSymmPathAvoid e₀ q) :
    ∀ {x y : Symmetrify V},
      @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y →
      @Quiver.Path (foldVertex a b) (foldQuiver e₀)
        (foldVertexMk (a := a) (b := b) x)
        (foldVertexMk (a := a) (b := b) y)
  | _, _, Path.nil =>
      @Quiver.Path.nil (foldVertex a b) (foldQuiver e₀) _
  | _, _, Path.cons p e =>
      @Quiver.Path.comp (foldVertex a b) (foldQuiver e₀) _ _ _
        (foldSymmMapPath e₀ ha q hq p)
        (foldSymmEdgePath e₀ ha e q hq)
def foldedMarkedGraph {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path V _ (allArrowTarget e₀) b)
    (hq : foldPathAvoid e₀ q) :
    @MarkedBinaryGraph G H (foldVertex a b) _ _
      (foldQuiver e₀) (foldHasReverse e₀) n :=
  @MarkedBinaryGraph.mk G H (foldVertex a b) _ _
    (foldQuiver e₀) (foldHasReverse e₀) n
    (foldVertexMk (a := a) (b := b) M.base)
    (foldLabelling M.labeling e₀)
    (fun i => foldMapPath e₀ ha q hq (M.loops i))
def foldedMarkedGraphSymm {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
      ((@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀))
      ((@Quiver.Symmetrify.of V qV).obj b))
    (hq : foldSymmPathAvoid e₀ q) :
    @MarkedBinaryGraph G H (foldVertex a b) _ _
      (foldQuiver e₀) (foldHasReverse e₀) n :=
  @MarkedBinaryGraph.mk G H (foldVertex a b) _ _
    (foldQuiver e₀) (foldHasReverse e₀) n
    (foldVertexMk (a := a) (b := b) M.base)
    (foldLabelling M.labeling e₀)
    (fun i => foldSymmMapPath e₀ ha q hq
      ((@Quiver.Symmetrify.of V qV).mapPath (M.loops i)))
def SymmEdgeOccurrence (e₀ : AllArrow (V := V))
    {x y : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y) : Prop :=
  ∃ u z : Symmetrify V,
    ∃ r : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x u,
    ∃ e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) u z,
    ∃ s : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) z y,
      p = r.comp (e.toPath.comp s) ∧
        (symmAllArrow e = e₀ ∨
          symmAllArrow e = allArrowReverse e₀)
end GeneralGrushko
end MarshallHall


