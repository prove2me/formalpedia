-- Prove2me | Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
-- name    : AlgebraicGeometry_EtaleKummerRestriction
-- status  : Definition
-- author  : @tomasz
-- created : 2026-11-29T05:12:53.38527+00:00
-- url     : https://prove2.me/theorems/2440d953-b3c1-5560-9b70-3a204d8ee693
-- title:
--   The sheaf of units and naturality of the étale Kummer boundary
-- statement:
--   Pullback of units induces a map of Kummer sequences and commutes with the boundary on cohomology.
-- source:
--   Stacks Project, Lemma 59.28.1, https://stacks.math.columbia.edu/tag/03PK.

import Definitions.hex_0e.hex_1b.Def_AlgebraicGeometry_EtaleCohomologyConnectingMaps
import Mathlib

noncomputable section

section

attribute [local instance] etaleHasSheafify etaleHasExt etaleEnoughInjectives

section
universe u

/- Global units -/
section

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Polynomial
open scoped LaurentPolynomial

namespace PhilipponEtaleUnits

/-- The group of global units, in additive notation, on each scheme. -/
def presheaf : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (Additive ((Scheme.Γ.obj U)ˣ))
  map f := AddCommGrpCat.ofHom (Units.map (Scheme.Γ.map f).hom.toMonoidHom).toAdditive
  map_id U := by
    rw [Scheme.Γ.map_id]
    rfl
  map_comp f g := by
    rw [Scheme.Γ.map_comp]
    rfl

private def laurent : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ[T;T⁻¹])

private def coordinate : (ULift.{u} ℤ[T;T⁻¹])ˣ :=
  ((LaurentPolynomial.isUnit_T (R := ℤ) 1).map ULift.ringEquiv.symm.toRingHom).unit

private theorem coordinate_val : (coordinate : ULift.{u} ℤ[T;T⁻¹]) =
    ULift.up (LaurentPolynomial.T 1) := IsUnit.unit_spec _

private theorem laurent_ext {R : CommRingCat.{u}} {f g : laurent.{u} ⟶ R}
    (h : Units.map f.hom.toMonoidHom coordinate = Units.map g.hom.toMonoidHom coordinate) :
    f = g := by
  apply CommRingCat.hom_ext
  let up : ℤ[T;T⁻¹] →+* ULift.{u} ℤ[T;T⁻¹] := ULift.ringEquiv.symm.toRingHom
  have he : f.hom.comp up = g.hom.comp up := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : ℤ[X]))
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
        Polynomial.toLaurent_C]
      have hc : LaurentPolynomial.C a = (a : ℤ[T;T⁻¹]) := map_intCast _ _
      rw [hc, map_intCast, map_intCast, map_intCast]
    · simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
      change f.hom (ULift.up (LaurentPolynomial.T 1)) = g.hom (ULift.up (LaurentPolynomial.T 1))
      have h' := congrArg (fun z : Rˣ => (z : R)) h
      simp only [Units.coe_map, coordinate_val] at h'
      exact h'
  ext x
  exact RingHom.congr_fun he x.down

/-- Evaluation at the Laurent coordinate classifies ring maps from the
Laurent polynomial ring by units. -/
private def laurentEquiv (R : CommRingCat.{u}) : (laurent.{u} ⟶ R) ≃ Rˣ where
  toFun f := Units.map f.hom.toMonoidHom coordinate
  invFun a := CommRingCat.ofHom ((LaurentPolynomial.eval₂ (Int.castRingHom R) a).comp
    ULift.ringEquiv.toRingHom)
  left_inv f := by
    apply laurent_ext
    apply Units.ext
    simp only [Units.coe_map, coordinate_val]
    change LaurentPolynomial.eval₂ (Int.castRingHom R)
      (Units.map f.hom.toMonoidHom coordinate) (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one, Units.coe_map, coordinate_val]
  right_inv a := by
    apply Units.ext
    simp only [Units.coe_map, coordinate_val]
    change LaurentPolynomial.eval₂ (Int.castRingHom R) a (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]

/-- The underlying set-valued presheaf is represented by the spectrum of
the Laurent polynomial ring. -/
def represented : (presheaf.{u} ⋙ forget AddCommGrpCat) ≅ yoneda.obj (Spec laurent.{u}) :=
  NatIso.ofComponents (fun U => Equiv.toIso <|
    (laurentEquiv (Scheme.Γ.obj U)).symm.trans <|
      (Equiv.trans ⟨fun f => f.op, fun f => f.unop, fun _ => rfl, fun _ => rfl⟩
        (ΓSpec.adjunction.homEquiv U.unop (op laurent.{u})))) (by
    intro U V f
    apply ConcreteCategory.hom_ext
    intro a
    change (Scheme.Γ.obj U)ˣ at a
    change ΓSpec.adjunction.homEquiv V.unop (op laurent.{u})
        ((laurentEquiv (Scheme.Γ.obj V)).symm (Units.map (Scheme.Γ.map f).hom.toMonoidHom a)).op =
      f.unop ≫ ΓSpec.adjunction.homEquiv U.unop (op laurent.{u})
        ((laurentEquiv (Scheme.Γ.obj U)).symm a).op
    rw [← ΓSpec.adjunction.homEquiv_naturality_left]
    congr 1
    apply Quiver.Hom.unop_inj
    change (laurentEquiv (Scheme.Γ.obj V)).symm (Units.map (Scheme.Γ.map f).hom.toMonoidHom a) =
      (laurentEquiv (Scheme.Γ.obj U)).symm a ≫ Scheme.Γ.map f
    apply (laurentEquiv (Scheme.Γ.obj V)).injective
    rw [Equiv.apply_symm_apply]
    change _ = Units.map (((laurentEquiv (Scheme.Γ.obj U)).symm a ≫
      Scheme.Γ.map f).hom.toMonoidHom) coordinate
    change _ = Units.map (Scheme.Γ.map f).hom.toMonoidHom
      ((laurentEquiv (Scheme.Γ.obj U)) ((laurentEquiv (Scheme.Γ.obj U)).symm a))
    rw [Equiv.apply_symm_apply])

theorem isSheaf_big : Presheaf.IsSheaf Scheme.etaleTopology presheaf.{u} := by
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
  apply (Presheaf.isSheaf_of_iso_iff represented).mpr
  apply Presheaf.IsSheaf.of_le
    (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)
  rw [isSheaf_iff_isSheaf_of_type]
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

end PhilipponEtaleUnits

end
end

/- Small étale units and roots of unity -/
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace PhilipponKummerSequence

/-- The étale sheaf of units is the restriction of the big representable
sheaf, with its pointwise abelian group structure. -/
def units (X : Scheme.{u}) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  ((underlying X).sheafPushforwardContinuous AddCommGrpCat X.smallEtaleTopology
    Scheme.etaleTopology).obj ⟨PhilipponEtaleUnits.presheaf, PhilipponEtaleUnits.isSheaf_big⟩

def power (X : Scheme.{u}) (n : ℕ) : units X ⟶ units X := n • 𝟙 (units X)

/-- The kernel of the power map is the sheaf of roots of unity. -/
abbrev roots (X : Scheme.{u}) (n : ℕ) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  kernel (power X n)

def sequence (X : Scheme.{u}) (n : ℕ) : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  ShortComplex.mk (kernel.ι (power X n)) (power X n) (kernel.condition _)


end PhilipponKummerSequence
end
end
end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open PhilipponEtaleBaseChangeComparison (baseChange map_isPullback)
open PhilipponEtaleClosedPushforward (pushforward)
open PhilipponEtalePrimeTorsionComparison (restrict restrict_boundary_along)
open PhilipponEtaleSmallSite (pullbackAdjunction pullbackSheaves)
open PhilipponKummerSequence (power roots sequence units)


namespace PhilipponKummerBaseChange

universe u

variable {X Y : Scheme.{u}} (a : Y ⟶ X)

/-- Pullback of global units on each étale chart. -/
def unitsToPushforward : units X ⟶ (pushforward a).obj (units Y) where
  hom :=
    { app := fun U => AddCommGrpCat.ofHom
        (Units.map (pullback.fst U.unop.hom a).appTop.hom.toMonoidHom).toAdditive
      naturality := by
        intro U V f
        apply AddCommGrpCat.ext
        intro x
        change Additive (Γ(U.unop.left, ⊤)ˣ) at x
        let z : Γ(U.unop.left, ⊤)ˣ := Additive.toMul x
        apply Units.ext
        let u := pullback.fst U.unop.hom a
        let v := pullback.fst V.unop.hom a
        let t := f.unop.left
        let g : pullback V.unop.hom a ⟶ pullback U.unop.hom a := ((baseChange a).map f.unop).left
        change (t.appTop ≫ v.appTop) (z : Γ(U.unop.left, ⊤)) =
          (u.appTop ≫ g.appTop) (z : Γ(U.unop.left, ⊤))
        rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, (map_isPullback a f.unop).w]
        rfl }

/-- Inverse images of the étale units sheaf map to the units sheaf. -/
def unitsComparison : (pullbackSheaves a).obj (units X) ⟶ units Y :=
  ((pullbackAdjunction a).homEquiv _ _).symm (unitsToPushforward a)

theorem unitsComparison_power (n : ℕ) :
    (pullbackSheaves a).map (power X n) ≫ unitsComparison a =
      unitsComparison a ≫ power Y n := by
  let L := pullbackSheaves a
  let : L.Additive := (pullbackAdjunction a).left_adjoint_additive
  change L.map (n • 𝟙 (units X)) ≫ unitsComparison a =
    unitsComparison a ≫ (n • 𝟙 (units Y))
  rw [L.map_nsmul, L.map_id, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id]

/-- Inverse image and pullback of units induce a map of Kummer sequences. -/
def sequenceComparison (n : ℕ) :
    (sequence X n).map (pullbackSheaves a) ⟶ sequence Y n := by
  let L := pullbackSheaves a
  let c := unitsComparison a
  let c₁ := kernel.lift (power Y n) (L.map (kernel.ι (power X n)) ≫ c) (by
    rw [Category.assoc, ← unitsComparison_power, ← Category.assoc, ← L.map_comp,
      kernel.condition, L.map_zero, zero_comp])
  exact
    { τ₁ := c₁
      τ₂ := c
      τ₃ := c
      comm₁₂ := kernel.lift_ι _ _ _
      comm₂₃ := (unitsComparison_power a n).symm }

@[reassoc]
theorem sequenceComparison_roots_ι (n : ℕ) :
    (sequenceComparison a n).τ₁ ≫ kernel.ι (power Y n) =
      (pullbackSheaves a).map (kernel.ι (power X n)) ≫ unitsComparison a :=
  (sequenceComparison a n).comm₁₂

/-- The Kummer connecting maps commute with cohomological restriction and the
induced maps of coefficients. -/
theorem restrict_boundary (n : ℕ) (hX : (sequence X n).ShortExact)
    (hY : (sequence Y n).ShortExact) (q : ℕ) (x : (units X).H q) :
    Sheaf.H.map (sequenceComparison a n).τ₁ (q + 1)
        (restrict a (roots X n) (q + 1) (x.comp hX.extClass rfl)) =
      (Sheaf.H.map (unitsComparison a) q (restrict a (units X) q x)).comp hY.extClass rfl := by
  exact restrict_boundary_along a hX hY (sequenceComparison a n) q x

end PhilipponKummerBaseChange

end

end


