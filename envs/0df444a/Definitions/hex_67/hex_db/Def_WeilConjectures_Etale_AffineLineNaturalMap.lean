-- Prove2me | Definitions.hex_67.hex_db.Def_WeilConjectures_Etale_AffineLineNaturalMap
-- name    : WeilConjectures_Etale_AffineLineNaturalMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:37:34.395684+00:00
-- url     : https://prove2.me/theorems/67dba1e7-f9ab-54fb-9b30-e740c4fe4312
-- title:
--   The natural map $R^2(\iota_U,\pi)_!\to R^2\pi_*$ for the affine line
-- statement:
--   For a ring $A$ and an abelian group $M$, `affineLineNaturalMap A M` is $R^2\pi_*$ of the augmentation $\iota_{U!}M\to M$, where $\iota_U:\mathbb A^1_A\to\mathbb P^1_A$ and $\pi:\mathbb P^1_A\to\operatorname{Spec}A$: the natural map $R^2(\iota_U,\pi)_!M\to R^2\pi_*M$ of Freitag–Kiehl II 1.9.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.9, p. 140. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_30.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineCoefficients

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The natural map $R^2(\iota_U,\pi)_!\to R^2\pi_*$ for the affine line -/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine

open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- The map `R²(ι_U, π)_! M ⟶ R² π_* M`: `R² π_*` of the augmentation `ι_U! M ⟶ M`. -/
def affineLineNaturalMap (A : Type) [CommRing A] (M : Ab.{1}) :
    (RfShriek.higher (P1.ιU A) (P1.π A) 2).obj (const (Spec (.of (Polynomial A))) M) ⟶
      (higherDirectImage (P1.π A) 2).obj (const (P1 A) M) :=
  (higherDirectImage (P1.π A) 2).map (etaleAug (P1.ιU A) M)

end WeilConjectures.Etale


