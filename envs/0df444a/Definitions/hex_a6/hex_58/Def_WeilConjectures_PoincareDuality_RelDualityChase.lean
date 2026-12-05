-- Prove2me | Definitions.hex_a6.hex_58.Def_WeilConjectures_PoincareDuality_RelDualityChase
-- name    : WeilConjectures_PoincareDuality_RelDualityChase
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T15:51:43.053472+00:00
-- url     : https://prove2.me/theorems/a65871ba-8fa8-5a29-843c-94b2ac6013dc
-- title:
--   The duality map
-- statement:
--   `dualMap F r s`: the map $\mathrm{Ext}^s_U(F,\mathbb Q_\ell/\mathbb Z_\ell)\to\operatorname{Hom}(H^r(X,j_!F),\mathbb Q_\ell/\mathbb Z_\ell)$, $r+s=2d$, given by the pairing and the trace.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e1.hex_93.Def_WeilConjectures_PoincareDuality_RelDualityLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The duality map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma shortExact_kernel {X : Scheme.{0}} {M F : SmallEtaleAbelianSheaf X} (p : M ⟶ F)
    (hp : Epi p) : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  mono_f := inferInstance
  epi_g := hp

section Dual

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

/-- The duality map `Ext^s(F, ℚ_ℓ/ℤ_ℓ) ⟶ Hom(H^r(X, j_! F), ℚ_ℓ/ℤ_ℓ)` for `r + s = 2d`. -/
noncomputable def dualMap (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) (r s : ℕ)
    (h : r + s = 2 * d) :
    Ext F (qSh ℓ (openCompl i).toScheme) s →+
      (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r →+ QlZl ℓ) :=
  AddMonoidHom.mk' (fun y ↦ Tr.comp ((cupHc ℓ i F r s (2 * d) h).flip y))
    (fun a b ↦ by ext x; simp [map_add])

end Dual

end WeilConjectures.PoincareDuality


