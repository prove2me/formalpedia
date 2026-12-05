-- Prove2me | Definitions.hex_8a.hex_83.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionCoefficient
-- name    : WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionCoefficient
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:42.434143+00:00
-- url     : https://prove2.me/theorems/8a833227-193a-5cc2-80f4-1dc4a1d8ec4f
-- title:
--   Global classes in higher direct images
-- statement:
--   `higherGlobalSectionHom f q F`: the map $H^q(X,F)\to\Gamma(Y,R^qf_*F)$, natural in $F$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global classes in higher direct images -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- The map `H^q(X, F) ⟶ Γ(Y, R^q f_* F)`. -/
def higherGlobalSectionHom {X Y : Scheme.{0}} (f : X ⟶ Y) (q : ℕ)
    (F : SmallEtaleAbelianSheaf X) :
    Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) F q →+
      ToType (((higherDirectImage f q).obj F).obj.obj (op (topEtale Y))) :=
  let e := (freeSheafFunctor (smallEtaleSiteTopology X)).mapIso
    ((bcTopIsTerminal f).uniqueUpToIso (termIsTerminal X))
  ((toHigherDirectImage f q F).app (op (topEtale Y))).hom.comp
    (extPrecompIso e F q).toAddMonoidHom

set_option backward.isDefEq.respectTransparency.types false in

theorem higherGlobalSection_coefficient {X Y : Scheme.{0}} (f : X ⟶ Y) (q : ℕ)
    {F G : SmallEtaleAbelianSheaf X} (a : F ⟶ G)
    (x : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) F q) :
    ((higherDirectImage f q).map a).hom.app (op (topEtale Y)) (higherGlobalSection f q x) =
      higherGlobalSection f q (x.comp (Ext.mk₀ a) (add_zero q)) := by
  let P := relH (smallEtaleSiteTopology X) (smallEtaleBaseChange f) q
  let T := topEtale Y
  let e := (freeSheafFunctor (smallEtaleSiteTopology X)).mapIso
    ((bcTopIsTerminal f).uniqueUpToIso (termIsTerminal X))
  let z := (extPrecompIso e F q) x
  have hnat := ConcreteCategory.congr_hom
    (NatTrans.congr_app (toSheafify_naturality (smallEtaleSiteTopology Y) (P.map a)) (op T)) z
  have hcomp : (P.map a).app (op T) z =
      (extPrecompIso e G q) (x.comp (Ext.mk₀ a) (add_zero q)) :=
    Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ e.hom) x (Ext.mk₀ a) (zero_add q)
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans
    (hnat.symm.trans ((ConcreteCategory.comp_apply _ _ _).trans
      (congrArg (fun w ↦ (toHigherDirectImage f q G).app (op T) w) hcomp)))

end WeilConjectures.PoincareDuality.TraceFK


