-- Prove2me | Definitions.hex_55.hex_78.Def_WeilConjectures_Etale_GaloisCech
-- name    : WeilConjectures_Etale_GaloisCech
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T15:58:35.310058+00:00
-- url     : https://prove2.me/theorems/557866b4-13c6-56a0-bb5d-d1fc566fa32b
-- title:
--   The Čech nerve of a finite Galois covering of fields in the small étale site, and the sections of $\mathbb G_m$ on it
-- statement:
--   Let $K\subseteq A\subseteq B$ be fields with $B/A$ finite Galois of group $G$ and $A/K$, $B/K$ finite separable.
--   - In commutative rings, $R_n=\prod_{G^n}B$ (as in `Amitsur`) is the wide pushout of $n+1$ copies of $A\to B$; dually $\operatorname{Spec}R_n$ is the wide pullback, with the cone given by the maps $\iota_k$ and the lift built from the coproduct property.
--   - A finite separable extension $L/K$ is étale, and $\operatorname{Spec}L\to\operatorname{Spec}K$ is an object of the small étale site of $\operatorname{Spec}K$ (two instances, `etale_of_isSeparable` and `etale_specMap`).
--   - For the one-element family $\operatorname{Spec}B\to\operatorname{Spec}A$ in this site, the $(n+1)$-fold term of its Čech nerve is isomorphic to $\operatorname{Spec}R_n$, its global sections to $R_n$, and the sections of $\mathbb G_m$ on it to the unit group $R_n^\times$.
--
--   Hence the Čech complex of $\mathbb G_m$ for this covering is the Amitsur complex of units, i.e. the standard cochain complex of $G$ with values in $B^\times$.
-- source:
--   Auxiliary statement of this formalization (standard étale cohomology (Čech cohomology of Galois coverings), no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_d5.hex_4c.Def_WeilConjectures_GaloisCohomology_Amitsur

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Čech nerve of a finite Galois covering of fields in the small étale site, and the sections of $\mathbb G_m$ on it -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.Etale.GaloisCech

open WeilConjectures.GaloisCohomology

set_option backward.isDefEq.respectTransparency.types false

section Ring

variable (A B : Type) [Field A] [Field B] [Algebra A B] [FiniteDimensional A B] [IsGalois A B]
  (n : ℕ)

/-- The diagram `op A ← op B` (`n + 1` copies) in `CommRingCatᵒᵖ`. -/
abbrev ringDiagram : WidePullbackShape (Fin (n + 1)) ⥤ CommRingCatᵒᵖ :=
  WidePullbackShape.wideCospan (op (CommRingCat.of A)) (fun _ ↦ op (CommRingCat.of B))
    (fun _ ↦ (CommRingCat.ofHom (algebraMap A B)).op)

/-- The cone with vertex `Rn A B n` over `ringDiagram`. -/
def ringCone : Cone (ringDiagram A B n) :=
  WidePullbackShape.mkCone (X := op (CommRingCat.of (Rn A B n)))
    (CommRingCat.ofHom (algebraMap A (Rn A B n))).op
    (fun k ↦ (CommRingCat.ofHom (ιn A B n k).toRingHom).op)
    (fun k ↦ by
      apply Quiver.Hom.unop_inj
      exact CommRingCat.hom_ext (RingHom.ext fun a ↦ (ιn A B n k).commutes a))

variable {A B n} in

/-- The `A`-algebra structure on the vertex of a cone over `ringDiagram`. -/
abbrev coneAlgebra (s : Cone (ringDiagram A B n)) : Algebra A s.pt.unop :=
  (s.π.app none).unop.hom.toAlgebra

variable {A B n} in

/-- The `A`-algebra maps `B → s.pt` given by a cone `s`. -/
def coneMaps (s : Cone (ringDiagram A B n)) :
    letI := coneAlgebra s
    Fin (n + 1) → (B →ₐ[A] s.pt.unop) :=
  letI := coneAlgebra s
  fun k ↦
    { toRingHom := (s.π.app (some k)).unop.hom
      commutes' := fun a ↦ by
        have := congr_arg (fun f ↦ f.unop.hom a) (s.w (WidePullbackShape.Hom.term k))
        exact this }

variable {A B n} in

/-- The lift `Rn A B n → s.pt` of a cone, by the coproduct property. -/
def liftAlgHom (s : Cone (ringDiagram A B n)) :
    letI := coneAlgebra s
    Rn A B n →ₐ[A] s.pt.unop :=
  letI := coneAlgebra s
  (isCoprod A B n s.pt.unop (coneMaps s)).exists.choose

lemma liftAlgHom_comp (s : Cone (ringDiagram A B n)) (k : Fin (n + 1)) :
    letI := coneAlgebra s
    (liftAlgHom s).comp (ιn A B n k) = coneMaps s k :=
  letI := coneAlgebra s
  (isCoprod A B n s.pt.unop (coneMaps s)).exists.choose_spec k

/-- `Rn A B n` is the limit of `ringDiagram` (coproduct of `n + 1` copies of `B` over `A`). -/
def ringConeIsLimit : IsLimit (ringCone A B n) where
  lift s := letI := coneAlgebra s; (CommRingCat.ofHom (liftAlgHom s).toRingHom).op
  fac s j := by
    let := coneAlgebra s
    apply Quiver.Hom.unop_inj
    rcases j with _ | k
    · apply CommRingCat.hom_ext
      ext a
      exact (liftAlgHom s).commutes a
    · apply CommRingCat.hom_ext
      ext b
      exact congr($(liftAlgHom_comp A B n s k) b)
  uniq s m hm := by
    let := coneAlgebra s
    apply Quiver.Hom.unop_inj
    let mA : Rn A B n →ₐ[A] s.pt.unop :=
      { toRingHom := m.unop.hom
        commutes' := fun a ↦ congr($(congr_arg Quiver.Hom.unop (hm none)).hom a) }
    have hmA : mA = liftAlgHom s := by
      refine (isCoprod A B n s.pt.unop (coneMaps s)).unique (fun k ↦ ?_)
        (liftAlgHom_comp A B n s)
      ext b
      exact congr($(congr_arg Quiver.Hom.unop (hm (some k))).hom b)
    apply CommRingCat.hom_ext
    exact congr_arg AlgHom.toRingHom hmA

end Ring

section Schemes

variable (K : Type) [Field K]

/-- The scheme `Spec K`. -/
abbrev SpecK : Scheme.{0} := Spec (CommRingCat.of K)

instance etale_of_isSeparable (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] : Algebra.Etale K L := by
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  exact ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

instance etale_specMap (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] : Etale (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  simp only [CommRingCat.hom_ofHom]
  exact RingHom.etale_algebraMap.mpr inferInstance

/-- `Spec L` as an object of the small étale site of `Spec K`. -/
abbrev etaleObj (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] : (SpecK K).Etale :=
  Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))

variable (A B : Type) [Field A] [Field B] [Algebra K A] [Algebra K B] [Algebra A B]
  [IsScalarTower K A B] [FiniteDimensional K A] [FiniteDimensional K B]
  [Algebra.IsSeparable K A] [Algebra.IsSeparable K B]

/-- The morphism `Spec B ⟶ Spec A` in the small étale site of `Spec K`. -/
def etaleHom : etaleObj K B ⟶ etaleObj K A :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap A B))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]) trivial

@[simp] lemma etaleHom_left :
    (etaleHom K A B).left = Spec.map (CommRingCat.ofHom (algebraMap A B)) := rfl

/-- The one-element family `Spec B ⟶ Spec A` in the small étale site of `Spec K`. -/
def galoisFamily : Cech.Family.{1} (etaleObj K A) :=
  ⟨PUnit, fun _ ↦ etaleObj K B, fun _ ↦ etaleHom K A B⟩

variable [FiniteDimensional A B] [IsGalois A B] (n : ℕ)

/-- The diagram of the Čech nerve, viewed in schemes, is isomorphic to `Spec` of `ringDiagram`. -/
def diagramIso (σ : Fin (n + 1) → (galoisFamily K A B).ι) :
    WidePullbackShape.wideCospan (etaleObj K A) (fun k ↦ (galoisFamily K A B).V (σ k))
        (Cech.arr (galoisFamily K A B) σ) ⋙ etaleToScheme (SpecK K) ≅
      ringDiagram A B n ⋙ Scheme.Spec :=
  NatIso.ofComponents (fun j ↦ match j with
    | none => Iso.refl _
    | some _ => Iso.refl _) (by
      rintro _ _ ⟨⟩
      · rw [WidePullbackShape.hom_id, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      · simp
        rfl)

/-- The term of the Čech nerve is isomorphic to `Spec (Rn A B n)`. -/
def nerveIso (σ : Fin (n + 1) → (galoisFamily K A B).ι) :
    (Cech.nerve (galoisFamily K A B) σ).left ≅ Spec (CommRingCat.of (Rn A B n)) :=
  (isLimitOfPreserves (etaleToScheme (SpecK K)) (limit.isLimit _)).conePointsIsoOfNatIso
    (isLimitOfPreserves Scheme.Spec (ringConeIsLimit A B n)) (diagramIso K A B n σ)

lemma nerveIso_hom_proj (σ : Fin (n + 1) → (galoisFamily K A B).ι) (k : Fin (n + 1)) :
    (nerveIso K A B n σ).hom ≫ Spec.map (CommRingCat.ofHom (ιn A B n k).toRingHom) =
      (Cech.proj (galoisFamily K A B) σ k).left := by
  have := IsLimit.conePointsIsoOfNatIso_hom_comp
    (isLimitOfPreserves (etaleToScheme (SpecK K)) (limit.isLimit _))
    (isLimitOfPreserves Scheme.Spec (ringConeIsLimit A B n)) (diagramIso K A B n σ) (some k)
  exact this.trans (Category.comp_id _)

lemma nerveIso_hom_base (σ : Fin (n + 1) → (galoisFamily K A B).ι) :
    (nerveIso K A B n σ).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Rn A B n))) =
      (Cech.base (galoisFamily K A B) σ).left := by
  have := IsLimit.conePointsIsoOfNatIso_hom_comp
    (isLimitOfPreserves (etaleToScheme (SpecK K)) (limit.isLimit _))
    (isLimitOfPreserves Scheme.Spec (ringConeIsLimit A B n)) (diagramIso K A B n σ) none
  exact this.trans (Category.comp_id _)

/-- The global sections of the term of the Čech nerve are isomorphic to `Rn A B n`. -/
def gammaIso (σ : Fin (n + 1) → (galoisFamily K A B).ι) :
    Scheme.Γ.obj (op (Cech.nerve (galoisFamily K A B) σ).left) ≅ CommRingCat.of (Rn A B n) :=
  (Scheme.Γ.mapIso (nerveIso K A B n σ).op).symm ≪≫ Scheme.ΓSpecIso (CommRingCat.of (Rn A B n))

/-- The ring map from the global sections of the nerve term to `Rn A B n`. -/
def gammaHom (σ : Fin (n + 1) → (galoisFamily K A B).ι) :
    Γ((Cech.nerve (galoisFamily K A B) σ).left, ⊤) →+* Rn A B n :=
  (gammaIso K A B n σ).hom.hom

/-- The ring map from `Rn A B n` to the global sections of the nerve term. -/
def gammaInv (σ : Fin (n + 1) → (galoisFamily K A B).ι) :
    Rn A B n →+* Γ((Cech.nerve (galoisFamily K A B) σ).left, ⊤) :=
  (gammaIso K A B n σ).inv.hom

@[simp] lemma gammaInv_gammaHom (σ : Fin (n + 1) → (galoisFamily K A B).ι) (x) :
    gammaInv K A B n σ (gammaHom K A B n σ x) = x :=
  congr($((gammaIso K A B n σ).hom_inv_id).hom x)

@[simp] lemma gammaHom_gammaInv (σ : Fin (n + 1) → (galoisFamily K A B).ι) (y) :
    gammaHom K A B n σ (gammaInv K A B n σ y) = y :=
  congr($((gammaIso K A B n σ).inv_hom_id).hom y)

/-- The sections of `Gm` on the nerve term are the units of `Rn A B n`. -/
def gmEquiv (σ : Fin (n + 1) → (galoisFamily K A B).ι) :
    ToType ((Gm (SpecK K)).obj.obj (op (Cech.nerve (galoisFamily K A B) σ))) ≃+
      Additive (Rn A B n)ˣ where
  toFun s := Additive.ofMul (Units.map (gammaHom K A B n σ : _ →* Rn A B n) (Gm.unit _ s))
  invFun r := Gm.mk _ (Units.map (gammaInv K A B n σ : Rn A B n →* _) (Additive.toMul r))
  left_inv s := by
    apply Gm.unit_injective
    ext
    simp
  right_inv r := by
    apply Additive.toMul.injective
    ext
    simp
  map_add' s t := by
    change Additive.ofMul (Units.map _ (Gm.unit _ s * Gm.unit _ t)) = _
    rw [map_mul]
    rfl

end Schemes

end WeilConjectures.Etale.GaloisCech


