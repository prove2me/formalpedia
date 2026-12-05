-- Prove2me | Definitions.hex_53.hex_23.Def_WeilConjectures_TraceFormula_FinitenessTraceBasicHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessTraceBasicHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:47.472099+00:00
-- url     : https://prove2.me/theorems/53236dd6-647a-5dc5-8dc6-e304a8ad3b76
-- title:
--   Traces are additive
-- statement:
--   If $b$ is a trace of $a$ and $b'$ of $a'$, then $b+b'$ is a trace of $a+a'$ (`IsTr.add`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_39.hex_63.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy1
import Definitions.hex_11.hex_34.Def_WeilConjectures_TraceFormula_FinitenessTraceBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Traces are additive -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X Y : Scheme.{u}} (π : Y ⟶ X) [AlgebraicGeometry.Etale π]

theorem IsTr.add [IsFinite π] {N : SmallEtaleAbelianSheaf X} {W : X.Etale}
    {a a' : ToType (N.obj.obj (op (bcE π W)))} {b b' : ToType (N.obj.obj (op W))}
    (h : IsTr π N a b) (h' : IsTr π N a' b') : IsTr π N (a + a') (b + b') := by
  intro Ω _ _ s x
  have : Finite (FibPt π s) := fibPt_finite (f := π) (s := s)
  change (Scheme.pointSmallEtale s).toPresheafFiber W x N.obj (b + b') =
    ∑ᶠ t : FibPt π s, (Scheme.pointSmallEtale s).toPresheafFiber _ (liftPtX π t x) N.obj (a + a')
  simp only [map_add]
  rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  exact congrArg₂ (· + ·) (h Ω s x) (h' Ω s x)

end WeilConjectures.TraceFormula.Finiteness


