-- Prove2me | Definitions.hex_93.hex_eb.Def_WeilConjectures_TraceFormula_ProjTorsionRq
-- name    : WeilConjectures_TraceFormula_ProjTorsionRq
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:55:16.25849+00:00
-- url     : https://prove2.me/theorems/93eb7a9f-f5e3-5df2-87f7-5030ee38631d
-- title:
--   Multiplication by an integer on Ext groups
-- statement:
--   In an abelian category, $n\cdot x$ is the pushforward of $x$ along $n\cdot\mathrm{id}$, and pushforward along zero is zero.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_84.Def_WeilConjectures_Etale_LambdaInjKill
import Definitions.hex_34.hex_b7.Def_WeilConjectures_P1Proper_ElemFibTorsion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Multiplication by an integer on Ext groups -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

lemma nsmul_ext_eq_push {C : Type*} [Category* C] [Abelian C] [HasExt C] {A B : C} {q : ℕ}
    (n : ℕ) (x : Ext A B q) : n • x = CohColim.push (n • 𝟙 B) x := by
  induction n with
  | zero => simp [CohColim.push_apply]
  | succ n ih =>
    rw [succ_nsmul, ih, succ_nsmul, CohColim.push_apply, CohColim.push_apply, Ext.mk₀_add,
      Ext.comp_add, Ext.comp_mk₀_id]

lemma push_zero {C : Type*} [Category* C] [Abelian C] [HasExt C] {A B B' : C} {q : ℕ}
    (x : Ext A B q) : CohColim.push (0 : B ⟶ B') x = 0 := by
  rw [CohColim.push_apply, Ext.mk₀_zero, Ext.comp_zero]

variable {X Y : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y] (f : Y ⟶ X) [QuasiCompact f]
  [QuasiSeparated f]

end WeilConjectures.TraceFormula.Proj


