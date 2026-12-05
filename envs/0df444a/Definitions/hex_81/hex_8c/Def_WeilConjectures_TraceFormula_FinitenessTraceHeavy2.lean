-- Prove2me | Definitions.hex_81.hex_8c.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessTraceHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:13:32.605918+00:00
-- url     : https://prove2.me/theorems/818cfe77-6812-57b2-802d-3b5e6d23ad64
-- title:
--   The trace morphism of a finite étale cover
-- statement:
--   For a finite étale $\pi:Y\to X$, the trace $\pi_*\pi^*N\to N$ sends a section $a$ over the base change of $W$ to the section $b$ over $W$ whose germ at every geometric point is the sum of the germs of $a$ at the points of the fibre (`IsTr`). `trApp` is the additive trace on sections, natural in $W$, and `trace π N` $:\pi_*\pi^*N\to N$ the resulting morphism of sheaves; for a cover of constant degree $d$, trace after unit is multiplication by $d$ (`trace_unit`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_53.hex_23.Def_WeilConjectures_TraceFormula_FinitenessTraceBasicHeavy
import Definitions.hex_05.hex_88.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace morphism of a finite étale cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X Y : Scheme.{u}} (π : Y ⟶ X) [AlgebraicGeometry.Etale π]

variable [IsFinite π]

/-- The trace on sections, as an additive map. -/
def trApp (N : SmallEtaleAbelianSheaf X) (W : X.Etale) :
    ToType (N.obj.obj (op (bcE π W))) →+ ToType (N.obj.obj (op W)) where
  toFun a := (exists_isTr π N W a).choose
  map_zero' := (exists_isTr π N W 0).choose_spec.unique π (IsTr.zero π)
  map_add' a a' := (exists_isTr π N W (a + a')).choose_spec.unique π
    ((exists_isTr π N W a).choose_spec.add π (exists_isTr π N W a').choose_spec)

lemma isTr_trApp (N : SmallEtaleAbelianSheaf X) (W : X.Etale)
    (a : ToType (N.obj.obj (op (bcE π W)))) : IsTr π N a (trApp π N W a) :=
  (exists_isTr π N W a).choose_spec

lemma trApp_eq_of_isTr {N : SmallEtaleAbelianSheaf X} {W : X.Etale}
    {a : ToType (N.obj.obj (op (bcE π W)))} {b : ToType (N.obj.obj (op W))}
    (h : IsTr π N a b) : trApp π N W a = b :=
  (isTr_trApp π N W a).unique π h

lemma trApp_naturality (N : SmallEtaleAbelianSheaf X) {W' W : X.Etale} (g : W' ⟶ W)
    (a : ToType (N.obj.obj (op (bcE π W)))) :
    trApp π N W' (N.obj.map (bcEMap π g).op a) = N.obj.map g.op (trApp π N W a) :=
  trApp_eq_of_isTr π ((isTr_trApp π N W a).restr π g)

/-- The trace morphism `π_* π^* N ⟶ N` of a finite étale `π`. -/
def trace (N : SmallEtaleAbelianSheaf X) :
    (smallEtalePushforward π).obj ((restr π).obj N) ⟶ N where
  hom :=
    { app := fun W ↦ AddCommGrpCat.ofHom (trApp π N W.unop)
      naturality := fun W W' g ↦ by
        ext a
        exact trApp_naturality π N g.unop a }

theorem trApp_unit {d : ℕ} (hd : HasFibDegree π d) (N : SmallEtaleAbelianSheaf X) (W : X.Etale)
    (b : ToType (N.obj.obj (op W))) :
    trApp π N W (N.obj.map ((etaleMapAdj π).counit.app W).op b) = d • b := by
  refine trApp_eq_of_isTr π fun Ω _ _ s x ↦ ?_
  have : Fintype (FibPt π s) := @Fintype.ofFinite _ (fibPt_finite (f := π) (s := s))
  have hx : ∀ t : FibPt π s,
      (Scheme.pointSmallEtale s).fiber.map ((etaleMapAdj π).counit.app W) (liftPtX π t x) = x := by
    intro t
    apply Over.OverMorphism.ext
    exact fibLift_fst (V := W) π s x.left (Over.w x) t
  have h2 : ∀ t : FibPt π s, germ N (liftPtX π t x)
      (N.obj.map ((etaleMapAdj π).counit.app W).op b) = germ N x b := fun t ↦
    (germ_map N (W' := bcE π W) (W := W) ((etaleMapAdj π).counit.app W) (liftPtX π t x) b).trans
      (congrArg (fun y ↦ germ N y b) (hx t))
  rw [finsum_congr h2, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    hd Ω s]
  exact map_nsmul _ _ _

theorem trace_unit_app {d : ℕ} (hd : HasFibDegree π d) (N : SmallEtaleAbelianSheaf X)
    (W : X.Etale) (b : ToType (N.obj.obj (op W))) :
    (trace π N).hom.app (op W) (((restrAdj π).unit.app N).hom.app (op W) b) = d • b :=
  trApp_unit π hd N W b

theorem trace_unit {d : ℕ} (hd : HasFibDegree π d) (N : SmallEtaleAbelianSheaf X) :
    (restrAdj π).unit.app N ≫ trace π N = d • 𝟙 N := by
  ext W b
  change (trace π N).hom.app W (((restrAdj π).unit.app N).hom.app W b) = (d • 𝟙 N).hom.app W b
  rw [trace_unit_app π hd N W.unop b]
  have key : ∀ n : ℕ, (n • 𝟙 N).hom.app W b = n • b := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
  exact (key d).symm

end WeilConjectures.TraceFormula.Finiteness


