-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.exists_split_section
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:41:57.388818+00:00
-- url     : https://prove2.me/submissions/226c36bb-d781-4408-9987-da8134ce7977

import Mathlib
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Theorems.hex_36.hex_4e.Thm_WeilConjectures_Etale_TraceFlat_exists_component_sections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.exists_split_section`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
  (F : SmallEtaleAbelianSheaf Y)

local notation "G" => Functor.obj (smallEtalePullback f) F
local notation "H" => Functor.obj (smallEtalePushforward f) G

set_option backward.isDefEq.respectTransparency.types false in

/-- A section of $f_*f^{*}F$ splits near a geometric point -/
theorem _root_.solution (V : Y.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V)
    (a : ToType ((H).obj.obj (op V))) :
    ∃ (U : Y.Etale) (u : (Scheme.pointSmallEtale s).fiber.obj U) (g : U ⟶ V)
      (P : FibPt f s → X.Etale) (i : ∀ t, P t ⟶ (smallEtaleBaseChange f).obj U)
      (b : FibPt f s → ToType (F.obj.obj (op U)))
      (p : ∀ t, Spec (.of K) ⟶ (P t).left),
      (Scheme.pointSmallEtale s).fiber.map g u = x ∧
      (∀ t, IsOpenImmersion (i t).left) ∧
      (⋃ t, Set.range (i t).left = Set.univ) ∧
      (∀ t t', t ≠ t' → Disjoint (Set.range (i t).left) (Set.range (i t').left)) ∧
      (∀ t, p t ≫ (i t).left = (liftPt f s t u).left) ∧
      (∀ t, (G).obj.map (i t).op ((H).obj.map g.op a) =
        (G).obj.map (i t).op
          (((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app (op U) (b t))) := by
  let pt := Scheme.pointSmallEtale s
  let η := (smallEtalePullbackPushforwardAdjunction f).unit.app F
  let Q := smallEtaleBaseChange f
  obtain ⟨U, u, g, b, hg, hb⟩ := exists_component_sections f s F V x a
  let aU := (H).obj.map g.op a
  have hb' (t : FibPt f s) : pt.toPresheafFiber U u F.obj (b t) =
      traceComponent f s F t (pt.toPresheafFiber U u (H).obj aU) := by
    exact (hb t).trans (congrArg (fun z ↦ traceComponent f s F t z)
      ((pt.toPresheafFiber_w_apply g u (H).obj a).trans
        (congrArg (fun y ↦ pt.toPresheafFiber V y (H).obj a) hg)).symm)
  choose W k w hw he using fun t : FibPt f s ↦
    exists_component_unit_refinement f s F U u t aU (b t) (hb' t)
  have hw' (t : FibPt f s) : (w t).left ≫ (k t).left = fibLift f s u.left (Over.w u) t :=
    congrArg (fun y ↦ y.left) (hw t)
  obtain ⟨_, U', g', l', hl', P, i, m, p, hlg, hi, hopen, hcov, hdisj, hp, _⟩ :=
    exists_point_cover f s U u.left (Over.w u) W k (fun t ↦ (w t).left) hw'
  let u' : pt.fiber.obj U' := Over.homMk l' hl'
  have hg' : pt.fiber.map g' u' = u := Over.OverMorphism.ext hlg
  refine ⟨U', u', g' ≫ g, P, i, fun t ↦ F.obj.map g'.op (b t), p,
    ?_, hopen, hcov, hdisj, hp, ?_⟩
  · rw [Functor.map_comp, comp_apply, hg', hg]
  · intro t
    have res (z : ToType ((G).obj.obj (op (Q.obj U)))) :
        (G).obj.map (i t).op ((G).obj.map (Q.map g').op z) =
          (G).obj.map (m t).op ((G).obj.map (k t).op z) := by
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      exact congrArg (fun h : P t ⟶ Q.obj U ↦ (G).obj.map h.op z) (hi t)
    have ha' : (H).obj.map (g' ≫ g).op a = (G).obj.map (Q.map g').op aU := by
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      rfl
    have hη : (G).obj.map (Q.map g').op (η.hom.app (op U) (b t)) =
        η.hom.app (op U') (F.obj.map g'.op (b t)) :=
      (ConcreteCategory.congr_hom (η.hom.naturality g'.op) (b t)).symm
    rw [ha', ← hη, res, res, he t]

end WeilConjectures.Etale.TraceFlat
end

end
