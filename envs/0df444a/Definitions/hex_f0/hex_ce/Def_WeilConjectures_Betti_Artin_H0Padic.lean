-- Prove2me | Definitions.hex_f0.hex_ce.Def_WeilConjectures_Betti_Artin_H0Padic
-- name    : WeilConjectures_Betti_Artin_H0Padic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:14:01.401169+00:00
-- url     : https://prove2.me/theorems/f0cedf8f-d8bf-58f1-b707-62daf70f4d70
-- title:
--   Degree-zero étale cohomology with $\mathbb Z/\ell^{\nu+1}$ coefficients as functions on connected components
-- statement:
--   Let $\ell$ be a prime and $X$ a noetherian scheme. Write $H^0(X,\mathbb Z/\ell^{\nu+1})$ for degree-zero étale cohomology with constant coefficients $\mathbb Z/\ell^{\nu+1}$.
--
--   - `E0fin ν`: an isomorphism $H^0(X,\mathbb Z/\ell^{\nu+1})\cong\{\text{functions }\pi_0(X)\to\mathbb Z/\ell^{\nu+1}\}$, through locally constant functions.
--   - `E0fin_redH`: it is compatible with reduction $\mathbb Z/\ell^{\nu+2}\to\mathbb Z/\ell^{\nu+1}$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0f.hex_ed.Def_WeilConjectures_Betti_Artin_Components
import Definitions.hex_e6.hex_78.Def_WeilConjectures_Betti_Artin_LocConst

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Degree-zero étale cohomology with $\mathbb Z/\ell^{\nu+1}$ coefficients as functions on connected components -/

noncomputable section

open CategoryTheory AlgebraicGeometry WeilConjectures.Etale TopologicalSpace

namespace FiniteFields.Betti.Artin

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) [NoetherianSpace X]

/-- Degree-zero étale cohomology with coefficients `ℤ/ℓ^(ν+1)` as functions from the connected components of `X` to `ℤ/ℓ^(ν+1)`. -/
def E0fin (ν : ℕ) : Hfin ℓ X ν 0 ≃+ (_root_.ConnectedComponents X → Lam.{0} ℓ ν) :=
  (H0Equiv X (Lam.{0} ℓ ν)).trans (locallyConstantEquiv _)

theorem E0fin_redH (ν : ℕ) (x : Hfin ℓ X (ν + 1) 0) (c : _root_.ConnectedComponents X) :
    E0fin ℓ X ν (redH ℓ X ν 0 x) c = (redLam.{0} ℓ ν) (E0fin ℓ X (ν + 1) x c) := by
  obtain ⟨y, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
  have h := H0Equiv_naturality X (redLam.{0} ℓ ν) x
  change locallyConstantEquiv _ (H0Equiv X _ (redH ℓ X ν 0 x)) (y : _root_.ConnectedComponents X) =
    redLam.{0} ℓ ν (locallyConstantEquiv _ (H0Equiv X _ x) (y : _root_.ConnectedComponents X))
  rw [locallyConstantEquiv_apply, locallyConstantEquiv_apply]
  have h' : H0Equiv X _ (redH ℓ X ν 0 x) = (H0Equiv X _ x).map (redLam.{0} ℓ ν) := h
  rw [h']
  rfl

end FiniteFields.Betti.Artin


