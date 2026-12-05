-- Prove2me | Definitions.hex_3a.hex_ae.Def_WeilConjectures_GaloisCohomology_Transfer
-- name    : WeilConjectures_GaloisCohomology_Transfer
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:31.15391+00:00
-- url     : https://prove2.me/theorems/3aae9b42-6cf6-5c2b-8a5c-36a4956c8be2
-- title:
--   Restriction and corestriction for a subgroup of finite index: the index kills cohomology that vanishes on the subgroup
-- statement:
--   Let $S\le G$ be a subgroup and $A$ a representation of $G$ over $k$. `coindRes S A` is the coinduction of the restriction of $A$ to $S$; `unitHom`: $A\to\mathrm{Coind}(\mathrm{Res}\,A)$, $a\mapsto(x\mapsto xa)$. For $S$ of finite index, the right cosets $S\backslash G$ are finite (instance `finite_quotient_rightRel`), `rightMul g` is the action of $g$ on them, `trFun` and `trHom`: $f\mapsto\sum_{Sx}x^{-1}f(x)$ is a map of representations with $\mathrm{trHom}\circ\mathrm{unitHom}=[G:S]$. The cohomology functors are additive (instance `functor_additive`), hence: if $H^n(S,A)=0$ then $[G:S]$ kills $H^n(G,A)$.
-- source:
--   Standard (restriction–corestriction). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction and corestriction for a subgroup of finite index: the index kills cohomology that vanishes on the subgroup -/

noncomputable section

universe u

open CategoryTheory Limits

namespace WeilConjectures.GaloisCohomology

variable {k G : Type u} [CommRing k] [Group G]

section Transfer

variable (S : Subgroup G) (A : Rep.{u} k G)

/-- The coinduction to `G` of the restriction of `A` to `S`. -/
abbrev coindRes : Rep k G := Rep.coind S.subtype (Rep.res S.subtype A)

/-- The map `A ⟶ Coind_S^G Res_S A`, `a ↦ (x ↦ x • a)`. -/
def unitHom : A ⟶ coindRes S A :=
  Rep.ofHom
    { toFun a := ⟨fun x ↦ A.ρ x a, fun s h ↦ by simp [map_mul]⟩
      map_add' a b := by ext; simp
      map_smul' c a := by ext; simp
      isIntertwining' g := by
        ext a x
        change A.ρ x (A.ρ g a) = A.ρ (x * g) a
        simp [map_mul] }

@[simp]
lemma unitHom_apply (a : A) (x : G) : ((unitHom S A).hom a).1 x = A.ρ x a := rfl

variable {S A}

/-- For `f` in the coinduced representation, the function `S x ↦ x⁻¹ • f x` on right cosets. -/
def trFun (f : coindRes S A) : Quotient (QuotientGroup.rightRel S) → A :=
  Quotient.lift (fun x ↦ A.ρ x⁻¹ (f.1 x)) fun x y hxy ↦ by
    obtain ⟨s, rfl⟩ : ∃ s : S, y = s.1 * x :=
      ⟨⟨y * x⁻¹, QuotientGroup.rightRel_apply.1 hxy⟩, by simp⟩
    have := f.2 s x
    simp only [Subgroup.coe_subtype, MonoidHom.coe_comp, Function.comp_apply] at this
    simp only [this, mul_inv_rev, map_mul, Module.End.mul_apply]
    rw [← Module.End.mul_apply (A.ρ (s : G)⁻¹), ← map_mul]
    simp

lemma trFun_mk (f : coindRes S A) (x : G) : trFun f ⟦x⟧ = A.ρ x⁻¹ (f.1 x) := rfl

/-- Right multiplication by `g` on the right cosets of `S`. -/
def rightMul (g : G) : Quotient (QuotientGroup.rightRel S) ≃ Quotient (QuotientGroup.rightRel S) where
  toFun := Quotient.map (· * g) fun x y (hxy : QuotientGroup.rightRel S x y) ↦ by
    change QuotientGroup.rightRel S _ _
    rw [QuotientGroup.rightRel_apply] at hxy ⊢; simpa [mul_assoc] using hxy
  invFun := Quotient.map (· * g⁻¹) fun x y (hxy : QuotientGroup.rightRel S x y) ↦ by
    change QuotientGroup.rightRel S _ _
    rw [QuotientGroup.rightRel_apply] at hxy ⊢; simpa [mul_assoc] using hxy
  left_inv q := by induction q using Quotient.inductionOn; simp [Quotient.map_mk]
  right_inv q := by induction q using Quotient.inductionOn; simp [Quotient.map_mk]

variable [S.FiniteIndex]

/-- A subgroup of finite index has finitely many right cosets. -/
instance finite_quotient_rightRel : Finite (Quotient (QuotientGroup.rightRel S)) :=
  Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm

variable (S A) in

/-- The transfer `f ↦ ∑_{S x} x⁻¹ • f x`, a map of representations. -/
def trHom : coindRes S A ⟶ A :=
  letI := Fintype.ofFinite (Quotient (QuotientGroup.rightRel S))
  Rep.ofHom
    { toFun f := ∑ q, trFun f q
      map_add' f₁ f₂ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        induction q using Quotient.inductionOn
        simp [trFun_mk]
      map_smul' c f := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        induction q using Quotient.inductionOn
        simp [trFun_mk]
      isIntertwining' g := by
        ext f
        change ∑ q, trFun (coindRes S A |>.ρ g f) q = A.ρ g (∑ q, trFun f q)
        rw [map_sum, ← (rightMul g).sum_comp (fun q ↦ A.ρ g (trFun f q))]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        induction q using Quotient.inductionOn with | h x =>
        simp only [rightMul, Equiv.coe_fn_mk, Quotient.map_mk, trFun_mk]
        change A.ρ x⁻¹ (f.1 (x * g)) = A.ρ g (A.ρ (x * g)⁻¹ (f.1 (x * g)))
        rw [← Module.End.mul_apply, ← map_mul]
        simp }

lemma unitHom_trHom : unitHom S A ≫ trHom S A = S.index • 𝟙 A := by
  let := Fintype.ofFinite (Quotient (QuotientGroup.rightRel S))
  ext a
  change ∑ q, trFun ((unitHom S A).hom a) q = _
  have : ∀ q, trFun ((unitHom S A).hom a) q = a := fun q ↦ by
    induction q using Quotient.inductionOn with | h x =>
    change A.ρ x⁻¹ (A.ρ x a) = a
    rw [← Module.End.mul_apply, ← map_mul]
    simp
  simp only [this, Finset.sum_const, Finset.card_univ]
  rw [Subgroup.index, ← Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel S),
    Nat.card_eq_fintype_card, Rep.nsmul_hom]
  rfl

end Transfer

/-- The group cohomology functors are additive. -/
instance functor_additive (n : ℕ) : (groupCohomology.functor k G n).Additive where
  map_add {X Y f g} := by
    change HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor k G).map (f + g)) n =
      HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor k G).map f) n +
        HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor k G).map g) n
    rw [Functor.map_add, HomologicalComplex.homologyMap_add]

theorem index_nsmul_eq_zero (S : Subgroup G) [S.FiniteIndex] (A : Rep.{u} k G) (n : ℕ)
    (h : IsZero (groupCohomology (Rep.res S.subtype A) n)) (x : groupCohomology A n) :
    S.index • x = 0 := by
  have hM : IsZero (groupCohomology (coindRes S A) n) :=
    h.of_iso (groupCohomology.coindIso (Rep.res S.subtype A) n)
  have h0 : (groupCohomology.functor k G n).map (unitHom S A ≫ trHom S A) = 0 := by
    rw [Functor.map_comp,
      show (groupCohomology.functor k G n).map (trHom S A) = 0 from hM.eq_of_src _ _,
      Limits.comp_zero]
  rw [unitHom_trHom, Functor.map_nsmul, CategoryTheory.Functor.map_id] at h0
  have := congr(($h0).hom x)
  rw [ModuleCat.hom_nsmul, ModuleCat.hom_id] at this
  exact this

end WeilConjectures.GaloisCohomology


