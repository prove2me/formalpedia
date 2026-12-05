-- Prove2me | Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement
-- name    : WeilConjectures_PoincareDuality_CurveTracePairingComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:46:41.398979+00:00
-- url     : https://prove2.me/theorems/b6631b2c-1746-534e-bae7-35678963d54e
-- title:
--   The cup product pairing on a proper scheme
-- statement:
--   `cupProper F r s d`: the pairing $H^r(X,F)\times\mathrm{Ext}^s(F,\mathbb Q_\ell/\mathbb Z_\ell)\toH^d(X,\mathbb Q_\ell/\mathbb Z_\ell)$; `ProperTraceDuality d Tr F`: composed with a trace, it identifies $\mathrm{Ext}^s$ with the dual of $H^r$ for $r+s=2d$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The cup product pairing on a proper scheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Proper

variable {X : Scheme.{0}}

/-- The pairing `H^r(X, F) × Ext^s(F, ℚ_ℓ/ℤ_ℓ) ⟶ H^d(X, ℚ_ℓ/ℤ_ℓ)`. -/
def cupProper (F : SmallEtaleAbelianSheaf X) (r s d : ℕ) (h : r + s = d) :
    SmallEtaleCohomology X F r →+ Ext F (qSh ℓ X) s →+ SmallEtaleCohomology X (qSh ℓ X) d :=
  Ext.bilinearComp _ _ _ r s d h

/-- The pairing with the trace identifies `Ext^s(F, ℚ_ℓ/ℤ_ℓ)` with the dual of `H^r(X, F)` for `r + s = 2d`. -/
def ProperTraceDuality (d : ℕ) (Tr : SmallEtaleCohomology X (qSh ℓ X) (2 * d) →+ QlZl ℓ)
    (F : SmallEtaleAbelianSheaf X) : Prop :=
  ∀ r s (h : r + s = 2 * d), Function.Bijective
    (fun y : Ext F (qSh ℓ X) s ↦ Tr.comp ((cupProper ℓ F r s (2 * d) h).flip y))

end Proper

end WeilConjectures.PoincareDuality


