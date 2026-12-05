-- Prove2me | solution 1 for WeilConjectures.Etale.linearSubstIso_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:10.388057+00:00
-- url     : https://prove2.me/submissions/13255c02-4525-414c-bf94-ee076ddcf8b1

import Mathlib
import Definitions.hex_88.hex_cc.Def_WeilConjectures_Etale_LinearSubst

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.linearSubstIso_isPullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale

/-- Linear substitutions are compatible with base change -/
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (d : ℕ)
    (M : Matrix.GeneralLinearGroup (Fin d) R) :
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ)))
      (linearSubstIso R' d (Matrix.GeneralLinearGroup.map φ M)).hom (linearSubstIso R d M).hom
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ))) := by
  refine IsPullback.of_vert_isIso ⟨?_⟩
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [linearSubst]
  · intro i
    simp [linearSubst, Matrix.GeneralLinearGroup.map]

end WeilConjectures.Etale
end

end
