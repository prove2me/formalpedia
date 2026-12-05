-- Prove2me | Definitions.hex_11.hex_34.Def_WeilConjectures_TraceFormula_FinitenessTraceBasic
-- name    : WeilConjectures_TraceFormula_FinitenessTraceBasic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:26.555497+00:00
-- url     : https://prove2.me/theorems/11341c80-f51e-5fb4-bd0b-6092794909f6
-- title:
--   Fibrewise sums of germs
-- statement:
--   For a finite étale $\pi:Y\to X$, the trace $\pi_*\pi^*N\to N$ sends a section $a$ over the base change of $W$ to the section $b$ over $W$ whose germ at every geometric point is the sum of the germs of $a$ at the points of the fibre (`IsTr`).
--   - `bcE`, `bcEMap`: the base change of an étale object along $\pi$; `liftPtX`: the lift of a geometric point to the base change through a point of the fibre; `germ`: the germ of a section.
--   - `IsTr` is unique, compatible with restriction and zero.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibrewise sums of germs -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X Y : Scheme.{u}} (π : Y ⟶ X) [AlgebraicGeometry.Etale π]

/-- The base change of an étale object `W` along `π`, viewed over `X`. -/
abbrev bcE (W : X.Etale) : X.Etale := (etaleMap π).obj ((smallEtaleBaseChange π).obj W)

/-- The base change of a map of étale objects along `π`. -/
abbrev bcEMap {W' W : X.Etale} (g : W' ⟶ W) : bcE π W' ⟶ bcE π W :=
  (etaleMap π).map ((smallEtaleBaseChange π).map g)

section Points

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ X}

/-- The geometric point of the base change determined by a point `t` of the fibre of `π`. -/
def liftPtX (t : FibPt π s) {W : X.Etale} (x : (Scheme.pointSmallEtale s).fiber.obj W) :
    (Scheme.pointSmallEtale s).fiber.obj (bcE π W) :=
  Over.homMk (fibLift π s x.left (Over.w x) t) (by
    change fibLift π s x.left (Over.w x) t ≫ pullback.snd W.hom π ≫ π = s
    rw [fibLift_snd_assoc, t.2])

lemma liftPtX_map (t : FibPt π s) {W' W : X.Etale} (g : W' ⟶ W)
    (x : (Scheme.pointSmallEtale s).fiber.obj W') :
    (Scheme.pointSmallEtale s).fiber.map (bcEMap π g) (liftPtX π t x) =
      liftPtX π t ((Scheme.pointSmallEtale s).fiber.map g x) := by
  apply Over.OverMorphism.ext
  exact fibLift_baseChange_map π s t g _ (Over.w x) _ (Over.w _) rfl

end Points

/-- The germ of a section at a geometric point. -/
abbrev germ (N : SmallEtaleAbelianSheaf X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {s : Spec (.of Ω) ⟶ X} {W : X.Etale} (x : (Scheme.pointSmallEtale s).fiber.obj W)
    (a : ToType (N.obj.obj (op W))) :
    ToType ((Scheme.pointSmallEtale s).presheafFiber.obj N.obj) :=
  (Scheme.pointSmallEtale s).toPresheafFiber W x N.obj a

lemma germ_map (N : SmallEtaleAbelianSheaf X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {s : Spec (.of Ω) ⟶ X} {W' W : X.Etale} (g : W' ⟶ W)
    (x : (Scheme.pointSmallEtale s).fiber.obj W') (a : ToType (N.obj.obj (op W))) :
    germ N x (N.obj.map g.op a) = germ N ((Scheme.pointSmallEtale s).fiber.map g x) a :=
  (Scheme.pointSmallEtale s).toPresheafFiber_w_apply g x N.obj a

/-- `b` is the trace of `a`: at each geometric point, the germ of `b` is the sum of the germs of `a` over the fibre. -/
def IsTr (N : SmallEtaleAbelianSheaf X) {W : X.Etale} (a : ToType (N.obj.obj (op (bcE π W))))
    (b : ToType (N.obj.obj (op W))) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (x : (Scheme.pointSmallEtale s).fiber.obj W),
    germ N x b = ∑ᶠ t : FibPt π s, germ N (liftPtX π t x) a

theorem eq_zero_of_germ (N : SmallEtaleAbelianSheaf X) {W : X.Etale}
    (d : ToType (N.obj.obj (op W)))
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X)
      (x : (Scheme.pointSmallEtale s).fiber.obj W), germ N x d = 0) : d = 0 := by
  have hloc : ∀ w : W.left, ∃ (V : X.Etale) (k : V ⟶ W),
      w ∈ Set.range k.left ∧ N.obj.map k.op d = 0 := by
    intro w
    let s := algPt W.left w ≫ W.hom
    let x : (Scheme.pointSmallEtale s).fiber.obj W := Over.homMk (algPt W.left w) rfl
    have h0 : germ N x d = germ N x 0 := (h _ s x).trans (map_zero _).symm
    obtain ⟨V, k, y, hy, hd⟩ :=
      ((Scheme.pointSmallEtale s).toPresheafFiber_eq_iff' _ _ _ _).1 h0
    let yl : Spec (.of (AlgebraicClosure (W.left.residueField w))) ⟶ V.left := y.left
    refine ⟨V, k, ⟨yl default, ?_⟩, by rw [hd, map_zero]⟩
    have h1 : yl ≫ k.left = algPt W.left w := congrArg (fun a ↦ a.left) hy
    rw [← Scheme.Hom.comp_apply, h1, algPt_default]
  choose V k hk hd using hloc
  refine isSeparated_ofArrows N k ?_ (fun w ↦ by rw [hd w, map_zero])
  exact Set.eq_univ_of_forall fun w ↦ Set.mem_iUnion.2 ⟨w, hk w⟩

theorem IsTr.unique {N : SmallEtaleAbelianSheaf X} {W : X.Etale}
    {a : ToType (N.obj.obj (op (bcE π W)))} {b b' : ToType (N.obj.obj (op W))}
    (h : IsTr π N a b) (h' : IsTr π N a b') : b = b' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_germ N _ fun Ω _ _ s x ↦ ?_
  change (Scheme.pointSmallEtale s).toPresheafFiber W x N.obj (b - b') = 0
  rw [map_sub]
  exact sub_eq_zero.2 ((h Ω s x).trans (h' Ω s x).symm)

theorem IsTr.restr {N : SmallEtaleAbelianSheaf X} {W' W : X.Etale} (g : W' ⟶ W)
    {a : ToType (N.obj.obj (op (bcE π W)))} {b : ToType (N.obj.obj (op W))}
    (h : IsTr π N a b) : IsTr π N (N.obj.map (bcEMap π g).op a) (N.obj.map g.op b) := by
  intro Ω _ _ s x
  rw [germ_map, h Ω s]
  refine finsum_congr fun t ↦ ?_
  rw [germ_map, liftPtX_map]

theorem IsTr.zero {N : SmallEtaleAbelianSheaf X} {W : X.Etale} :
    IsTr π N (W := W) 0 0 := by
  intro Ω _ _ s x
  change (Scheme.pointSmallEtale s).toPresheafFiber W x N.obj 0 =
    ∑ᶠ t : FibPt π s, (Scheme.pointSmallEtale s).toPresheafFiber _ (liftPtX π t x) N.obj 0
  simp only [map_zero, finsum_zero]

end WeilConjectures.TraceFormula.Finiteness


