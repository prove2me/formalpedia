-- Prove2me | Definitions.hex_4b.hex_87.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineTopLevelsHeavy2
-- name    : WeilConjectures_PoincareDuality_TraceFKAffineLineTopLevelsHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T16:00:13.916404+00:00
-- url     : https://prove2.me/theorems/4b87b3b0-722a-5f44-932b-e6dc607e1de8
-- title:
--   The top cohomology of the affine line
-- statement:
--   `affineLineTop`: the compatible system $R^2\pi_!\Lambda_\nu\cong\Lambda_\nu$ for the affine line.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ab.hex_08.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineHigherHeavy
import Definitions.hex_f1.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineTopLevelsHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The top cohomology of the affine line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine


namespace WeilConjectures.PoincareDuality.TraceFK

/-- The compatible system `R²π_! Λ_ν ≅ Λ_ν` for the affine line. -/
def affineLineTop (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] :
    CurveTr.Dsh ℓ (Spec (.of (Polynomial A))) ⋙ RfShriek.higher (P1.ιU A) (P1.π A) 2 ≅
      CurveTr.Dsh ℓ (Spec (.of A)) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (CurveTr.Lseq ℓ) (affineLineHigherExcision A) ≪≫
    (Functor.associator _ _ _).symm ≪≫ (projectiveLineKummerLevels ℓ hℓ A).symm

end WeilConjectures.PoincareDuality.TraceFK


