-- Prove2me | Definitions.hex_83.hex_b7.Def_WeilConjectures_Etale_SepLimit_IsLimitEtaleConeDefs
-- name    : WeilConjectures_Etale_SepLimit_IsLimitEtaleConeDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:22:42.44515+00:00
-- url     : https://prove2.me/theorems/83b72ee2-a453-582b-93c5-4f1823958971
-- title:
--   The system of finite subextensions of $K_s/F$ and the étale schemes $\operatorname{Spec}(C\otimes_FL)$
-- statement:
--   Let $K_s/F$ be a field extension and $C$ an $F$-algebra. The file introduces:
--
--   - `FinSub F Ks`: the finite-dimensional intermediate fields $F\subseteq L\subseteq K_s$, with their inclusion order (instances: partial order, nonempty, directed);
--   - `ringDiag F Ks C`: the functor $L\mapsto C\otimes_FL$ to commutative rings;
--   - `ringCocone F Ks C`: its cocone with vertex $C\otimes_FK_s$;
--   - `etaleSystem F Ks C` (for $K_s/F$ separable): the functor from the opposite of `FinSub F Ks` to étale schemes over $\operatorname{Spec}C$, $L\mapsto\operatorname{Spec}(C\otimes_FL)$;
--   - `etaleCone F Ks C`: the cone with vertex $\operatorname{Spec}(C\otimes_FK_s)$ over the underlying diagram of schemes.
-- source:
--   Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 2.1 (tag 01YW), p. 2. P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, 2.3.3, reductions a)–e) in the proof of Proposition 2.3, pp. 60–61 (PDF pp. 65–66). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_04.Def_WeilConjectures_Etale_ProLimitGlobal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The system of finite subextensions of $K_s/F$ and the étale schemes $\operatorname{Spec}(C\otimes_FL)$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct IntermediateField

namespace WeilConjectures.Etale.SepLimit

variable (F Ks : Type) [Field F] [Field Ks] [Algebra F Ks]

/-- Finite-dimensional intermediate fields of `Ks / F`. -/
abbrev FinSub : Type := {L : IntermediateField F Ks // FiniteDimensional F L}

/-- The inclusion order on finite subextensions. Registered as an instance. -/
instance instPartialOrderFinSub : PartialOrder (FinSub F Ks) := Subtype.partialOrder _

/-- The set of finite subextensions is nonempty. Registered as an instance. -/
instance instNonemptyFinSub : Nonempty (FinSub F Ks) :=
  ⟨⟨F⟮(0 : Ks)⟯, adjoin.finiteDimensional isIntegral_zero⟩⟩

/-- Finite subextensions form a directed set (compositum). Registered as an instance. -/
instance instIsDirectedFinSubLe : IsDirected (FinSub F Ks) (· ≤ ·) :=
  ⟨fun L₁ L₂ ↦
    haveI := L₁.2
    haveI := L₂.2
    ⟨⟨L₁.1 ⊔ L₂.1, inferInstance⟩, le_sup_left (a := L₁.1), le_sup_right (a := L₁.1)⟩⟩

variable (C : Type) [CommRing C] [Algebra F C]

/-- The functor `L ↦ C ⊗[F] L` on finite subextensions. -/
@[simps]
def ringDiag : FinSub F Ks ⥤ CommRingCat.{0} where
  obj L := CommRingCat.of (C ⊗[F] L.1)
  map {L L'} h := CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id F C)
    (IntermediateField.inclusion h.le)).toRingHom
  map_id L := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c k => rfl
    | add x y hx hy => simp_all
  map_comp {L L' L''} f g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c k => rfl
    | add x y hx hy => simp_all

/-- The cocone of `ringDiag` with vertex `C ⊗[F] Ks`. -/
@[simps]
def ringCocone : Cocone (ringDiag F Ks C) where
  pt := CommRingCat.of (C ⊗[F] Ks)
  ι.app L := CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id F C)
    (IsScalarTower.toAlgHom F L.1 Ks)).toRingHom
  ι.naturality {L L'} h := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul c k => rfl
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

/-- The cofiltered system `L ↦ Spec (C ⊗[F] L)` of étale schemes over `Spec C`. -/
@[simps]
def etaleSystem [Algebra.IsSeparable F Ks] :
    (FinSub F Ks)ᵒᵖ ⥤ (Spec (CommRingCat.of C)).Etale where
  obj L :=
    haveI := L.unop.2
    haveI : Algebra.IsSeparable F L.unop.1 := Algebra.isSeparable_tower_bot_of_isSeparable F _ Ks
    haveI : Algebra.FormallyEtale F L.unop.1 :=
      Algebra.FormallyEtale.of_isSeparable F L.unop.1
    haveI : Algebra.FinitePresentation F L.unop.1 :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    haveI : Algebra.Etale F L.unop.1 := ⟨inferInstance, inferInstance⟩
    MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom
      (algebraMap C (C ⊗[F] L.unop.1)))) ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr
        ((RingHom.etale_algebraMap (R := C) (S := C ⊗[F] L.unop.1)).mpr inferInstance))
  map {L L'} h := MorphismProperty.Over.homMk (Spec.map ((ringDiag F Ks C).map h.unop))
    (by
      change Spec.map ((ringDiag F Ks C).map h.unop) ≫ Spec.map (CommRingCat.ofHom
        (algebraMap C (C ⊗[F] L'.unop.1))) = Spec.map (CommRingCat.ofHom
          (algebraMap C (C ⊗[F] L.unop.1)))
      refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      rfl) trivial
  map_id L := by
    apply MorphismProperty.Over.Hom.ext
    change Spec.map ((ringDiag F Ks C).map (𝟙 L.unop)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Spec.map_id]
  map_comp f g := by
    apply MorphismProperty.Over.Hom.ext
    refine Eq.trans ?_ (MorphismProperty.Comma.comp_left _ _).symm
    change Spec.map ((ringDiag F Ks C).map (g.unop ≫ f.unop)) =
      Spec.map ((ringDiag F Ks C).map f.unop) ≫ Spec.map ((ringDiag F Ks C).map g.unop)
    rw [CategoryTheory.Functor.map_comp, Spec.map_comp]

/-- The cone with vertex `Spec (C ⊗[F] Ks)` over the schemes of `etaleSystem`. -/
def etaleCone [Algebra.IsSeparable F Ks] : Cone (WeilConjectures.Etale.ProLim.Ed (etaleSystem F Ks C)) where
  pt := Spec (CommRingCat.of (C ⊗[F] Ks))
  π :=
    { app := fun L ↦ Spec.map ((ringCocone F Ks C).ι.app L.unop)
      naturality := fun {L L'} h ↦ by
        change 𝟙 _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map ((ringDiag F Ks C).map h.unop)
        exact (Category.id_comp _).trans ((congrArg Spec.map ((ringCocone F Ks C).w h.unop)).symm.trans
          (Spec.map_comp _ _)) }

end WeilConjectures.Etale.SepLimit


