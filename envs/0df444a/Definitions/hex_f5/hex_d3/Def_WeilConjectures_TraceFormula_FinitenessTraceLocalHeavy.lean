-- Prove2me | Definitions.hex_f5.hex_d3.Def_WeilConjectures_TraceFormula_FinitenessTraceLocalHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessTraceLocalHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:53:15.392021+00:00
-- url     : https://prove2.me/theorems/f5d34ca2-0816-5b84-a7ad-3d9eb0d67af0
-- title:
--   Traces exist locally
-- statement:
--   For $\pi$ finite étale, every section $a$ has a trace on some étale neighbourhood of each point (`exists_isTr_local`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_98.hex_7b.Thm_WeilConjectures_TraceFormula_Finiteness_exists_splitNbhd

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Traces exist locally -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X Y : Scheme.{u}} (π : Y ⟶ X) [AlgebraicGeometry.Etale π]

namespace SplitNbhd

variable {π} {W : X.Etale} (D : SplitNbhd π W)

section Fib

variable {Ω : Type u} [Field Ω] {s : Spec (.of Ω) ⟶ X}
  (l : Spec (.of Ω) ⟶ D.V.left) (hl : l ≫ D.V.hom = s)

variable [IsSepClosed Ω] (x : (Scheme.pointSmallEtale s).fiber.obj D.V)

end Fib

end SplitNbhd

theorem exists_isTr_local [IsFinite π] (N : SmallEtaleAbelianSheaf X) (W : X.Etale)
    (a : ToType (N.obj.obj (op (bcE π W)))) (w : W.left) :
    ∃ (V : X.Etale) (k : V ⟶ W) (b : ToType (N.obj.obj (op V))),
      w ∈ Set.range k.left ∧ IsTr π N (N.obj.map (bcEMap π k).op a) b := by
  obtain ⟨D, hw⟩ := exists_splitNbhd π W w
  exact ⟨D.V, D.k, _, hw, D.isTr_localTr N _⟩

end WeilConjectures.TraceFormula.Finiteness


