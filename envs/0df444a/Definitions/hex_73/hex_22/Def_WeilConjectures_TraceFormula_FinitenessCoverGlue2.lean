-- Prove2me | Definitions.hex_73.hex_22.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2
-- name    : WeilConjectures_TraceFormula_FinitenessCoverGlue2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:06.943566+00:00
-- url     : https://prove2.me/theorems/7322f924-eb32-502d-94ec-980c731d5868
-- title:
--   Every point lies in an affine open
-- statement:
--   For every $x\in X$ there is an affine open containing $x$ (`exists_affine_mem`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5f.hex_06.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Every point lies in an affine open -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X} {M₀ : Type u} [AddCommGroup M₀]
  [Finite M₀] (hL : LocFramed L M₀)

lemma exists_affine_mem (x : X) : ∃ V : X.affineOpens, x ∈ V.1 := by
  obtain ⟨V, hV, hx, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top x)
  exact ⟨⟨V, hV⟩, hx⟩

end WeilConjectures.TraceFormula.Finiteness


