-- Prove2me | Definitions.hex_1b.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorConstRestriction
-- name    : WeilConjectures_PoincareDuality_TraceFKGeneratorConstRestriction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:35:59.799651+00:00
-- url     : https://prove2.me/theorems/1beda268-8fc3-5205-aff8-bd8ce91f03fd
-- title:
--   Restriction of constant sheaves
-- statement:
--   `restrConstIso`: the restriction of a constant sheaf along an étale map is constant, on constant sections.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_46.hex_2f.Def_WeilConjectures_Etale_PullbackH0

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction of constant sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {W V : Scheme.{0}} (b : W ⟶ V) (A : Ab.{1})

set_option backward.isDefEq.respectTransparency.types false in
private theorem betaConst_top_cst (x : A) :
    (betaConst b A).hom.app (op (⊤_ SmallEtaleSite V)) (cst A (⊤_ _) x) =
      cst A ((smallEtaleBaseChange b).obj (⊤_ _)) x := by
  let e := PreservesTerminal.iso (smallEtaleBaseChange b)
  let G := const W A
  have h := ConcreteCategory.congr_hom (betaConst_unit b A) x
  rw [ConcreteCategory.comp_apply, constAdj_homEquiv_apply, tsIso_app,
    ← Adjunction.homEquiv_id, constAdj_homEquiv_apply] at h
  have hh : G.obj.map e.inv.op
      ((betaConst b A).hom.app (op (⊤_ SmallEtaleSite V)) (cst A (⊤_ _) x)) =
      cst A (⊤_ SmallEtaleSite W) x := by
    exact h
  apply (ConcreteCategory.bijective_of_isIso (G.obj.map e.inv.op)).1
  exact hh.trans (cst_map A e.inv x).symm

variable [Etale b]

/-- The restriction of the constant sheaf `A` along `b` is the constant sheaf `A`. -/
abbrev restrConstIso : (restr b).obj (const V A) ≅ const W A :=
  (restrIsoPullback b).app (const V A) ≪≫ constIso b A

set_option backward.isDefEq.respectTransparency.types false in
private theorem betaConst_eq_restr_unit :
    betaConst b A =
      (restrAdj b).unit.app (const V A) ≫ (smallEtalePushforward b).map (restrConstIso b A).hom := by
  change (smallEtalePullbackPushforwardAdjunction b).homEquiv _ _ (constIso b A).hom = _
  rw [Adjunction.homEquiv_unit]
  have h := Adjunction.unit_leftAdjointUniq_hom_app (restrAdj b)
    (smallEtalePullbackPushforwardAdjunction b) (const V A)
  rw [← h]
  simp only [restrConstIso, Iso.trans_hom, Functor.map_comp, Category.assoc, restrIsoPullback]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem restrConstIso_bc_top (x : A) :
    (restrConstIso b A).hom.hom.app (op ((smallEtaleBaseChange b).obj (⊤_ SmallEtaleSite V)))
      (cst A ((etaleMap b).obj ((smallEtaleBaseChange b).obj (⊤_ _))) x) =
      cst A ((smallEtaleBaseChange b).obj (⊤_ _)) x := by
  let T := (⊤_ SmallEtaleSite V)
  let ψ := (restrConstIso b A).hom
  have h := congrArg (fun f ↦ f.hom.app (op T) (cst A T x)) (betaConst_eq_restr_unit b A)
  change _ = ψ.hom.app (op ((smallEtaleBaseChange b).obj T))
    ((const V A).obj.map ((etaleMapAdj b).counit.app T).op (cst A T x)) at h
  exact (congrArg (ψ.hom.app (op ((smallEtaleBaseChange b).obj T)))
    (cst_map A ((etaleMapAdj b).counit.app T) x)).symm.trans
      (h.symm.trans (betaConst_top_cst b A x))

set_option backward.isDefEq.respectTransparency.types false in

theorem restrConstIso_cst (T : SmallEtaleSite W) (x : A) :
    (restrConstIso b A).hom.hom.app (op T) (cst A ((etaleMap b).obj T) x) = cst A T x := by
  let T₀ := (smallEtaleBaseChange b).obj (⊤_ SmallEtaleSite V)
  let ρ := (terminalIsTerminal.isTerminalObj (smallEtaleBaseChange b) (⊤_ SmallEtaleSite V)).from T
  let ψ := (restrConstIso b A).hom
  have h := NatTrans.naturality_apply ψ.hom ρ.op (cst A ((etaleMap b).obj T₀) x)
  change ψ.hom.app (op T)
      ((const V A).obj.map ((etaleMap b).map ρ).op (cst A ((etaleMap b).obj T₀) x)) =
    (const W A).obj.map ρ.op (ψ.hom.app (op T₀) (cst A ((etaleMap b).obj T₀) x)) at h
  rw [cst_map, restrConstIso_bc_top b A x, cst_map] at h
  exact h

set_option backward.isDefEq.respectTransparency.types false in

theorem restrConstIso_inv_cst (T : SmallEtaleSite W) (x : A) :
    (restrConstIso b A).inv.hom.app (op T) (cst A T x) =
      cst A ((etaleMap b).obj T) x := by
  let e := restrConstIso b A
  have h := congrArg (fun f ↦ f.hom.app (op T) (cst A ((etaleMap b).obj T) x)) e.hom_inv_id
  change e.inv.hom.app (op T) (e.hom.hom.app (op T) (cst A ((etaleMap b).obj T) x)) =
    cst A ((etaleMap b).obj T) x at h
  rw [restrConstIso_cst b A] at h
  exact h

end WeilConjectures.PoincareDuality.TraceFK


