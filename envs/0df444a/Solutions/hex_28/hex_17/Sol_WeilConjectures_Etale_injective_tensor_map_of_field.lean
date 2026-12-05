-- Prove2me | solution 1 for WeilConjectures.Etale.injective_tensor_map_of_field
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:38.142999+00:00
-- url     : https://prove2.me/submissions/17ca1a9c-e295-4237-93c1-d7fd19d76db4

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.injective_tensor_map_of_field`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace WeilConjectures.Etale

/-- $B\otimes_RK_s\to B\otimes_RK$ is injective -/
theorem _root_.solution (R B Ks K : Type) [CommRing R] [CommRing B] [Field Ks]
    [Field K] [Algebra R B] [Algebra R Ks] [Algebra R K] [Algebra Ks K] [IsScalarTower R Ks K] :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id R B)
      (IsScalarTower.toAlgHom R Ks K)) := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap Ks K)
    (LinearMap.ker_eq_bot.mpr (algebraMap Ks K).injective)
  let r' : K →ₗ[R] Ks := r.restrictScalars R
  refine Function.LeftInverse.injective (g := LinearMap.lTensor B r') fun x ↦ ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b k =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, IsScalarTower.coe_toAlgHom',
      LinearMap.lTensor_tmul]
    congr 1
    exact LinearMap.congr_fun hr k
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end WeilConjectures.Etale
end

end
