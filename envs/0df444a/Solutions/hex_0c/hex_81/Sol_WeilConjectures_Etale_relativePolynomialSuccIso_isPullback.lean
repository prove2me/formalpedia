-- Prove2me | solution 1 for WeilConjectures.Etale.relativePolynomialSuccIso_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:09:04.259258+00:00
-- url     : https://prove2.me/submissions/ad3212f4-26d0-4290-8403-55b7fe5325e5

import Mathlib
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativePolynomialSuccIso_isPullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK (relativePolynomialSuccIso)

namespace WeilConjectures.Etale

/-- The identification $A[x_1,\dots,x_{d+1}]=A[x_1,\dots,x_d][x]$ is compatible with base change -/
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
    (d : ℕ) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.map (σ := Fin d) φ))))
      (relativePolynomialSuccIso A' d).hom (relativePolynomialSuccIso A d).hom
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin (d + 1)) φ))) := by
  refine IsPullback.of_vert_isIso ⟨?_⟩
  change Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.map (σ := Fin d) φ))) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.finSuccEquiv A d).toRingHom) =
    Spec.map (CommRingCat.ofHom (MvPolynomial.finSuccEquiv A' d).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin (d + 1)) φ))
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [MvPolynomial.finSuccEquiv_apply]
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

end WeilConjectures.Etale
end

end
