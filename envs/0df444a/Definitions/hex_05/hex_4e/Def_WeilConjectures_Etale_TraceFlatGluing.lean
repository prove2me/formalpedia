-- Prove2me | Definitions.hex_05.hex_4e.Def_WeilConjectures_Etale_TraceFlatGluing
-- name    : WeilConjectures_Etale_TraceFlatGluing
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:41:59.973299+00:00
-- url     : https://prove2.me/theorems/054ebc8d-58ad-5a39-9979-7a224f5caa46
-- title:
--   Trace sections and gluing them into a trace map
-- statement:
--   Let $f:X\to Y$ be a finite morphism of schemes (universe $0$) and $F$ an abelian sheaf on $Y_{ét}$.
--   - `IsTraceSection f F a b`: A section $a$ of $f_*f^{*}F$ over $V$ and a section $b$ of $F$ over $V$ form a trace section when, at every geometric point $s$ with algebraically closed field, the germ of $b$ is the weighted sum over the fibre points $t$ over $s$ of the components of the germ of $a$; trace sections restrict and are unique, and they glue from local ones.
--   - `LocallyRealizesTrace f F`: every section of $f_*f^{*}F$ has, near each point, a trace section.
--   - `traceSectionMap`, `traceOfLocal`: then the trace sections define a morphism $f_*f^{*}F\to F$ whose stalks are the weighted stalk traces (`traceOfLocal_stalk`).
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization
import Definitions.hex_a8.hex_db.Def_WeilConjectures_TraceFormula_FinitenessTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Trace sections and gluing them into a trace map -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness (germ germ_map eq_zero_of_germ exists_lift_pt)

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (F : SmallEtaleAbelianSheaf Y)

local notation "H" => Functor.obj (smallEtalePushforward f)
  (Functor.obj (smallEtalePullback f) F)

/-- A section of `F` is the weighted fibre sum of a section of `f_* f^* F` at every geometric point. -/
def IsTraceSection {V : Y.Etale} (a : ToType ((H).obj.obj (op V)))
    (b : ToType (F.obj.obj (op V))) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
    (x : (Scheme.pointSmallEtale s).fiber.obj V),
    germ F x b = weightedStalkTrace f s F (fibreWeight f s) (germ H x a)

theorem IsTraceSection.restrict {V W : Y.Etale} (g : W ⟶ V)
    {a : ToType ((H).obj.obj (op V))} {b : ToType (F.obj.obj (op V))}
    (h : IsTraceSection f F a b) :
    IsTraceSection f F ((H).obj.map g.op a) (F.obj.map g.op b) := by
  intro K _ _ s x
  exact (germ_map F g x b).trans
    ((h K s ((Scheme.pointSmallEtale s).fiber.map g x)).trans
      (congrArg (fun z ↦ weightedStalkTrace f s F (fibreWeight f s) z)
        (germ_map H g x a).symm))

theorem IsTraceSection.unique {V : Y.Etale}
    {a : ToType ((H).obj.obj (op V))} {b c : ToType (F.obj.obj (op V))}
    (hb : IsTraceSection f F a b) (hc : IsTraceSection f F a c) : b = c := by
  apply sub_eq_zero.mp
  refine eq_zero_of_germ F (b - c) (fun K _ _ s x ↦ ?_)
  change (Scheme.pointSmallEtale s).toPresheafFiber V x F.obj (b - c) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr ((hb K s x).trans (hc K s x).symm)

set_option backward.isDefEq.respectTransparency.types false in

theorem exists_traceSection_of_local (V : Y.Etale)
    (a : ToType ((H).obj.obj (op V)))
    (h : ∀ v : V.left, ∃ (W : Y.Etale) (g : W ⟶ V)
      (b : ToType (F.obj.obj (op W))),
      v ∈ Set.range g.left ∧ IsTraceSection f F ((H).obj.map g.op a) b) :
    ∃ b, IsTraceSection f F a b := by
  choose W g b hcov hb using h
  have hsurj : ⋃ v, Set.range (g v).left = Set.univ :=
    Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.mpr ⟨v, hcov v⟩
  have hS : Sieve.ofArrows W g ∈ smallEtaleSiteTopology Y V :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff g).mpr hsurj
  have hF := (isSheaf_forget_ab F) _ hS
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate] at hF
  have hcomp : Presieve.Arrows.Compatible (F.obj ⋙ forget AddCommGrpCat) g b := by
    intro i j Z gi gj hij
    have h₁ := (hb i).restrict f F gi
    have h₂ := (hb j).restrict f F gj
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] at h₁ h₂
    rw [hij] at h₁
    exact IsTraceSection.unique f F h₁ h₂
  obtain ⟨z, hz, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp hF b hcomp
  refine ⟨z, fun K _ _ s x ↦ ?_⟩
  let xl : Spec (.of K) ⟶ V.left := x.left
  let v := xl default
  obtain ⟨x', hx'⟩ := exists_lift_pt (g v) x (fun xl' hxl' ↦ by rw [hxl']; exact hcov v)
  have h₁ : F.obj.map (g v).op z = b v := hz v
  have h₂ := germ_map H (g v) x' a
  rw [hx'] at h₂
  exact ((germ_map F (g v) x' z).trans (congrArg (fun y ↦ germ F y z) hx')).symm.trans
    ((congrArg (fun y ↦ germ F x' y) h₁).trans
      ((hb v K s x').trans (congrArg (fun y ↦ weightedStalkTrace f s F (fibreWeight f s) y) h₂)))

/-- Every section of `f_* f^* F` locally has a trace section. -/
def LocallyRealizesTrace : Prop :=
  ∀ (V : Y.Etale) (a : ToType ((H).obj.obj (op V))) (v : V.left),
    ∃ (W : Y.Etale) (g : W ⟶ V) (b : ToType (F.obj.obj (op W))),
      v ∈ Set.range g.left ∧ IsTraceSection f F ((H).obj.map g.op a) b

/-- The additive map on sections sending a section to its trace section. -/
def traceSectionMap (h : LocallyRealizesTrace f F) (V : Y.Etale) :
    ToType ((H).obj.obj (op V)) →+ ToType (F.obj.obj (op V)) where
  toFun a := (exists_traceSection_of_local f F V a (h V a)).choose
  map_zero' := IsTraceSection.unique f F
    (exists_traceSection_of_local f F V 0 (h V 0)).choose_spec
    (fun _ _ _ s _ ↦ by
      change _ = weightedStalkTrace _ _ _ _ _
      simp only [germ, map_zero]
      exact (weightedStalkTrace f s F (fibreWeight f s)).hom.map_zero.symm)
  map_add' a c := by
    apply IsTraceSection.unique f F
      (exists_traceSection_of_local f F V (a + c) (h V (a + c))).choose_spec
    intro K _ _ s x
    simp only [germ, map_add]
    exact (congrArg₂ (· + ·)
      ((exists_traceSection_of_local f F V a (h V a)).choose_spec K s x)
      ((exists_traceSection_of_local f F V c (h V c)).choose_spec K s x)).trans
        ((weightedStalkTrace f s F (fibreWeight f s)).hom.map_add (germ H x a) (germ H x c)).symm

/-- The trace morphism `f_* f^* F ⟶ F` glued from local trace sections. -/
def traceOfLocal (h : LocallyRealizesTrace f F) : H ⟶ F where
  hom :=
    { app := fun V ↦ AddCommGrpCat.ofHom (traceSectionMap f F h V.unop)
      naturality := fun U V k ↦ by
        ext a
        apply IsTraceSection.unique f F
          (exists_traceSection_of_local f F V.unop _ (h V.unop _)).choose_spec
        exact (exists_traceSection_of_local f F U.unop a (h U.unop a)).choose_spec.restrict
          f F k.unop }

set_option backward.isDefEq.respectTransparency.types false in
theorem traceOfLocal_stalk (h : LocallyRealizesTrace f F)
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y) :
    (Scheme.pointSmallEtale s).sheafFiber.map (traceOfLocal f F h) =
      weightedStalkTrace f s F (fibreWeight f s) := by
  let pt := Scheme.pointSmallEtale s
  apply pt.presheafFiber_hom_ext
  intro V x
  ext a
  have hg := pt.toPresheafFiber_naturality_apply (traceOfLocal f F h).hom V x a
  exact hg.trans ((exists_traceSection_of_local f F V a (h V a)).choose_spec K s x)

end WeilConjectures.Etale.TraceFlat


