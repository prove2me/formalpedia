-- Prove2me | Definitions.hex_3a.hex_c5.Def_WeilConjectures_TraceFormula_FinitenessTraceLocal
-- name    : WeilConjectures_TraceFormula_FinitenessTraceLocal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:54.665048+00:00
-- url     : https://prove2.me/theorems/3ac5d623-61d9-5890-83ad-a42ad89c2d88
-- title:
--   Split neighbourhoods of a finite étale cover
-- statement:
--   `SplitNbhd π W` (structure): an étale neighbourhood $V\to W$ over which the base change of $\pi$ splits as $n$ sections $\tau_i$. `fibPtOf`, `fibPt`: the points of the geometric fibre given by the sections, a bijection; `localTr`: the sum $\sum_i\tau_i^*a$, a trace of $a$ (`isTr_localTr`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_11.hex_34.Def_WeilConjectures_TraceFormula_FinitenessTraceBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Split neighbourhoods of a finite étale cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X Y : Scheme.{u}} (π : Y ⟶ X) [AlgebraicGeometry.Etale π]

/-- An étale neighbourhood over which the base change of `π` splits into `n` sections. -/
structure SplitNbhd (W : X.Etale) where

  V : X.Etale

  k : V ⟶ W

  n : ℕ

  τ : Fin n → (V ⟶ bcE π V)
  τ_fst : ∀ i, (τ i).left ≫ pullback.fst V.hom π = 𝟙 V.left
  isOpenImmersion : ∀ i, IsOpenImmersion (τ i).left
  cover : ∀ y : (bcE π V).left, ∃ i, y ∈ Set.range (τ i).left
  disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (τ i).left) (Set.range (τ j).left)

namespace SplitNbhd

variable {π} {W : X.Etale} (D : SplitNbhd π W)

section Fib

variable {Ω : Type u} [Field Ω] {s : Spec (.of Ω) ⟶ X}
  (l : Spec (.of Ω) ⟶ D.V.left) (hl : l ≫ D.V.hom = s)

/-- The point of the geometric fibre given by the section `τ i`. -/
def fibPtOf (i : Fin D.n) : FibPt π s :=
  ⟨l ≫ (D.τ i).left ≫ pullback.snd D.V.hom π, by
    have h1 : pullback.snd D.V.hom π ≫ π = pullback.fst D.V.hom π ≫ D.V.hom :=
      pullback.condition.symm
    have h2 : (D.τ i).left ≫ pullback.fst D.V.hom π = 𝟙 D.V.left := D.τ_fst i
    calc (l ≫ (D.τ i).left ≫ pullback.snd D.V.hom π) ≫ π
        = l ≫ ((D.τ i).left ≫ pullback.fst D.V.hom π) ≫ D.V.hom := by
          simp only [Category.assoc, h1]
      _ = s := by rw [h2, Category.id_comp, hl]⟩

lemma comp_τ (i : Fin D.n) :
    l ≫ (D.τ i).left = fibLift π s l hl (D.fibPtOf l hl i) := by
  apply pullback.hom_ext
  · have h2 : (D.τ i).left ≫ pullback.fst D.V.hom π = 𝟙 D.V.left := D.τ_fst i
    rw [Category.assoc, h2, Category.comp_id]
    exact (fibLift_fst (V := D.V) π s l hl (D.fibPtOf l hl i)).symm
  · rw [Category.assoc]
    exact (fibLift_snd (V := D.V) π s l hl (D.fibPtOf l hl i)).symm

theorem bijective_fibPtOf : Function.Bijective (D.fibPtOf l hl) := by
  constructor
  · intro i j hij
    have h : l ≫ (D.τ i).left = l ≫ (D.τ j).left := by
      apply pullback.hom_ext
      · rw [Category.assoc, D.τ_fst, Category.assoc, D.τ_fst]
      · simpa [fibPtOf] using congrArg Subtype.val hij
    by_contra hne
    refine Set.disjoint_left.1 (D.disjoint i j hne) ⟨l default, rfl⟩ ⟨l default, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
  · intro t
    let z : Spec (.of Ω) ⟶ pullback D.V.hom π := pullback.lift l t.1 (by rw [t.2, hl])
    obtain ⟨i, hi⟩ := D.cover (z default)
    have : IsOpenImmersion (D.τ i).left := D.isOpenImmersion i
    have hrange : Set.range z ⊆ Set.range (D.τ i).left := by
      rintro _ ⟨p, rfl⟩
      rwa [Subsingleton.elim p default]
    let m := IsOpenImmersion.lift (D.τ i).left z hrange
    have hm : m ≫ (D.τ i).left = z := IsOpenImmersion.lift_fac _ _ _
    have hml : m = l := by
      have h1 := congrArg (· ≫ pullback.fst D.V.hom π) hm
      simp only [Category.assoc, D.τ_fst, Category.comp_id] at h1
      rw [h1]
      exact pullback.lift_fst _ _ _
    refine ⟨i, Subtype.ext ?_⟩
    change l ≫ (D.τ i).left ≫ pullback.snd D.V.hom π = t.1
    rw [← hml, ← Category.assoc, hm]
    exact pullback.lift_snd _ _ _

variable [IsSepClosed Ω] (x : (Scheme.pointSmallEtale s).fiber.obj D.V)

/-- `fibPtOf` at the geometric point `x`. -/
abbrev fibPt (i : Fin D.n) : FibPt π s := D.fibPtOf x.left (Over.w x) i

lemma map_τ (i : Fin D.n) :
    (Scheme.pointSmallEtale s).fiber.map (D.τ i) x = liftPtX π (D.fibPt x i) x :=
  Over.OverMorphism.ext (D.comp_τ x.left (Over.w x) i)

lemma bijective_fibPt : Function.Bijective (D.fibPt x) :=
  D.bijective_fibPtOf x.left (Over.w x)

end Fib

/-- The local trace `Σ_i τ_i^* a` on a split neighbourhood. -/
def localTr (N : SmallEtaleAbelianSheaf X) (a : ToType (N.obj.obj (op (bcE π D.V)))) :
    ToType (N.obj.obj (op D.V)) :=
  ∑ i, N.obj.map (D.τ i).op a

theorem isTr_localTr (N : SmallEtaleAbelianSheaf X) (a : ToType (N.obj.obj (op (bcE π D.V)))) :
    IsTr π N a (D.localTr N a) := by
  intro Ω _ _ s x
  have hφ := D.bijective_fibPt x
  rw [← finsum_comp_equiv (Equiv.ofBijective _ hφ), finsum_eq_sum_of_fintype]
  change (Scheme.pointSmallEtale s).toPresheafFiber D.V x N.obj (∑ i, N.obj.map (D.τ i).op a) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change germ N x (N.obj.map (D.τ i).op a) = germ N (liftPtX π (D.fibPt x i) x) a
  rw [germ_map, map_τ]

end SplitNbhd

end WeilConjectures.TraceFormula.Finiteness


