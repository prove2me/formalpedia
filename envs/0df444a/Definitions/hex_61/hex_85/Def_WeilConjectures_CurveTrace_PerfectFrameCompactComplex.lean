-- Prove2me | Definitions.hex_61.hex_85.Def_WeilConjectures_CurveTrace_PerfectFrameCompactComplex
-- name    : WeilConjectures_CurveTrace_PerfectFrameCompactComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:38:49.18495+00:00
-- url     : https://prove2.me/theorems/6185c492-9a4b-532c-8362-d8c22880600e
-- title:
--   Deck transformations as a group homomorphism
-- statement:
--   `deckGroupHom R`: $\operatorname{Aut}M\to\operatorname{Aut}(P)^{\mathrm{op}}$, $e\mapsto$ the deck transformation of $e$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_25.Def_WeilConjectures_CurveTrace_PerfectFrameTorsorSplit
import Definitions.hex_b1.hex_22.Def_WeilConjectures_CurveTrace_PerfectGaloisCompactComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Deck transformations as a group homomorphism -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale MulOpposite
open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FrameCover

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} {L : SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] {U : X.Etale} (R : RelRepr L M U)

/-- Deck transformations as a homomorphism into the opposite automorphism group. -/
def deckGroupHom : Group M →* (Aut R.P)ᵐᵒᵖ where
  toFun g := op (deckIso R g.toAdd)
  map_one' := by
    apply unop_injective
    apply Iso.ext
    exact deck_refl R
  map_mul' g h := by
    apply unop_injective
    apply Iso.ext
    change deck R (h.toAdd.trans g.toAdd) = deck R g.toAdd ≫ deck R h.toAdd
    exact deck_trans R h.toAdd g.toAdd

end WeilConjectures.CurveTrace.FrameCover

namespace WeilConjectures.CurveTrace.FrameCompact

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} (U : X.Opens) {L : SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] (R : FiniteFrameCover L M) (n : ℕ)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

end WeilConjectures.CurveTrace.FrameCompact


