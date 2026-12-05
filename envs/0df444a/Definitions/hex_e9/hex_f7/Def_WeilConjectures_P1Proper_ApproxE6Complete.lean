-- Prove2me | Definitions.hex_e9.hex_f7.Def_WeilConjectures_P1Proper_ApproxE6Complete
-- name    : WeilConjectures_P1Proper_ApproxE6Complete
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:08.402191+00:00
-- url     : https://prove2.me/theorems/e9f701ed-3900-5d48-98ff-e4e27c10ea67
-- title:
--   The closed fibre of the completed base change
-- statement:
--   For a local ring $A$, the closed fibre $X_0$ is the closed fibre of $X\times_A\hat A$ (a cartesian square along `fibreToHat`); for $A$ noetherian, `quotEquivResidue` is the isomorphism $\hat A/\mathfrak m\hat A\cong\kappa$, compatible with `evκ`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_9d.Def_WeilConjectures_P1Proper_ApproxE6
import Definitions.hex_94.hex_c3.Def_WeilConjectures_P1Proper_Etaleness
import Definitions.hex_0c.hex_2d.Def_WeilConjectures_P1Proper_ThickenSystem

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The closed fibre of the completed base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.ApproxE6

open WeilConjectures.P1Proper WeilConjectures.P1Proper.FFaith WeilConjectures.P1Proper.LimitDescent WeilConjectures.ArtinApprox

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]

lemma isPullback_fibreToHat {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) :
    IsPullback (fibreToHat f) (pullback.snd f (ικ A)) (pullback.snd f (ιhat A))
      (Spec.map (CommRingCat.ofHom (evκ A))) := by
  have e : Spec.map (CommRingCat.ofHom (evκ A)) ≫ ιhat A = ικ A := by
    rw [specMap_comp_specMap, evκ_comp_algebraMap]
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f (ιhat A))
  rw [e, fibreToHat, pullback.lift_fst]
  exact IsPullback.of_hasPullback f (ικ A)

variable (A) in

/-- The isomorphism `Â ⧸ 𝔪 Â ≃ κ`. -/
def quotEquivResidue [IsNoetherianRing A] :
    AdicCompletion (maximalIdeal A) A ⧸ ((maximalIdeal A).map
      (algebraMap A (AdicCompletion (maximalIdeal A) A))) ^ (0 + 1) ≃+* ResidueField A :=
  (Ideal.quotEquivOfEq (by
    rw [zero_add, pow_one]
    exact (AdicCompletion.ker_evalOneₐ_eq_map _ (IsNoetherian.noetherian (maximalIdeal A))).symm)).trans
    (RingHom.quotientKerEquivOfSurjective (f := evκ A)
      (AdicCompletion.evalOneₐ_surjective (maximalIdeal A)))

lemma quotEquivResidue_comp [IsNoetherianRing A] :
    (quotEquivResidue A).toRingHom.comp (algebraMap (AdicCompletion (maximalIdeal A) A)
      (AdicCompletion (maximalIdeal A) A ⧸ ((maximalIdeal A).map
        (algebraMap A (AdicCompletion (maximalIdeal A) A))) ^ (0 + 1))) = evκ A := by
  ext x
  rfl

end WeilConjectures.P1Proper.ApproxE6


