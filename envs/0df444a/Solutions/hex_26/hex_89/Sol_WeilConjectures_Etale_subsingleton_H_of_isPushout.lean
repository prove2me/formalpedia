-- Prove2me | solution 1 for WeilConjectures.Etale.subsingleton_H_of_isPushout
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:20.834045+00:00
-- url     : https://prove2.me/submissions/93b6ae0c-6a4b-4be8-a6d8-ea5e4f1a8faa

import Mathlib
import Theorems.hex_f4.hex_1b.Thm_WeilConjectures_Etale_subsingleton_H_of_ringRetract
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.subsingleton_H_of_isPushout`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing FiniteFields.Etale
open scoped TensorProduct
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- Vanishing transported along a pushout square -/
theorem _root_.solution {R O L P : CommRingCat.{0}} (φ : R ⟶ O) (ψ : R ⟶ L)
    (i : O ⟶ P) (j : L ⟶ P) (hP : IsPushout φ ψ i j) (Λ : Ab.{1}) (v : ℕ)
    (hT : letI := φ.hom.toAlgebra; letI := ψ.hom.toAlgebra
      Subsingleton (SmallEtaleCohomology (Spec (.of (O ⊗[R] L)))
        (const (Spec (.of (O ⊗[R] L))) Λ) v)) :
    Subsingleton (SmallEtaleCohomology (Spec P) (const (Spec P) Λ) v) := by
  let _ := φ.hom.toAlgebra; let _ := ψ.hom.toAlgebra
  let e := ((CommRingCat.isPushout_tensorProduct R O L).isoIsPushout _ _ hP).commRingCatIsoToRingEquiv
  exact subsingleton_H_of_ringRetract e.symm.toRingHom e.toRingHom
    (fun x ↦ e.apply_symm_apply x) Λ v hT

end WeilConjectures.Etale
end

end
