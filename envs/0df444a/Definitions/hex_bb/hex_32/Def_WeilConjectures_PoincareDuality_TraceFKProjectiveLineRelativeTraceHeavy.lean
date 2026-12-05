-- Prove2me | Definitions.hex_bb.hex_32.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineRelativeTraceHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKProjectiveLineRelativeTraceHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:15:32.542912+00:00
-- url     : https://prove2.me/theorems/bb329648-1203-5e73-b780-dc186153e87f
-- title:
--   The relative trace of the projective line
-- statement:
--   Here `projectiveLineKummerClass` is the Kummer class of $\mathcal O(1)$ in $H^2(\mathbb P^1_A,\mu_m)$, for $m$ invertible and a primitive $m$-th root of unity in $A$. `projectiveLineRelativeTrace`: $R^2\pi_*(\mathbb Z/m)\to\mathbb Z/m$ on $\operatorname{Spec}A$, inverse to the Kummer map.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerIso
import Theorems.hex_b5.hex_e4.Thm_WeilConjectures_PoincareDuality_TraceFK_isIso_projectiveLineKummerMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The relative trace of the projective line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve

open GrothendieckTopology

namespace WeilConjectures.PoincareDuality.TraceFK

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
  (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
  (hm : IsUnit (m : Γ(P1 A, ⊤))) (hmA : IsUnit (m : A))

set_option backward.isDefEq.respectTransparency.types false in

/-- The relative trace `R²π_*(ℤ/m) ⟶ ℤ/m` of the projective line. -/
def projectiveLineRelativeTrace :
    (higherDirectImage (P1.π A) 2).obj (constZN (P1 A) m) ⟶ constZN (Spec (.of A)) m := by
  letI : IsIso (projectiveLineKummerMap A m hζ hu hm) :=
    WeilConjectures.PoincareDuality.TraceFK.isIso_projectiveLineKummerMap K m hζ hu hm hmA
  exact -(inv (projectiveLineKummerMap A m hζ hu hm))

end WeilConjectures.PoincareDuality.TraceFK


