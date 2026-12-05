-- Prove2me | Definitions.hex_d1.hex_38.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineRelativeTraceHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKAffineLineRelativeTraceHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T15:59:39.421091+00:00
-- url     : https://prove2.me/theorems/d13815ea-b233-5dc8-bafc-2e4da31fc690
-- title:
--   The relative trace of the affine line
-- statement:
--   `affineLineRelativeTraceIso`: $R^2\pi_!(\mathbb Z/m)\cong\mathbb Z/m$ for $\pi:\mathbb A^1_A\to\operatorname{Spec}A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ab.hex_08.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineHigherHeavy
import Definitions.hex_bb.hex_32.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineRelativeTraceHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The relative trace of the affine line -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine

namespace WeilConjectures.PoincareDuality.TraceFK

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
  (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
  (hm : IsUnit (m : Γ(P1 A, ⊤))) (hmA : IsUnit (m : A))

set_option backward.isDefEq.respectTransparency.types false in

/-- `R²π_!(ℤ/m) ≅ ℤ/m` for the affine line over `A`. -/
def affineLineRelativeTraceIso :
    (RfShriek.higher (P1.ιU A) (P1.π A) 2).obj (constZN (Spec (.of (Polynomial A))) m) ≅
      constZN (Spec (.of A)) m := by
  let e := projectiveLineKummerMap A m hζ hu hm
  letI : IsIso e := WeilConjectures.PoincareDuality.TraceFK.isIso_projectiveLineKummerMap K m hζ hu hm hmA
  let t := projectiveLineRelativeTrace K m hζ hu hm hmA
  let T : (higherDirectImage (P1.π A) 2).obj (constZN (P1 A) m) ≅ constZN (Spec (.of A)) m :=
    { hom := t
      inv := -e
      hom_inv_id := by
        change (-inv e) ≫ (-e) = _
        rw [Preadditive.neg_comp_neg, IsIso.inv_hom_id]
      inv_hom_id := by
        change (-e) ≫ (-inv e) = _
        rw [Preadditive.neg_comp_neg, IsIso.hom_inv_id] }
  exact (affineLineHigherExcision A).app (ZN.{0} m) ≪≫ T

end WeilConjectures.PoincareDuality.TraceFK


