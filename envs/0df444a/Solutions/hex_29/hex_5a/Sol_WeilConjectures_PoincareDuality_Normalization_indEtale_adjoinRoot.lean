-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.Normalization.indEtale_adjoinRoot
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:37.825422+00:00
-- url     : https://prove2.me/submissions/9a5e987d-8902-4601-9d71-438f06c4ab77

import Mathlib
import Definitions.hex_5a.hex_67.Def_WeilConjectures_PoincareDuality_AcycLocalNormalization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.Normalization.indEtale_adjoinRoot`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.Normalization

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Core

open Polynomial TensorProduct

variable {C D : Type} [CommRing C] [IsDomain C] [CommRing D] [Algebra C D]
  (q : Ideal D) [q.IsPrime]

variable (R : Type) [CommRing R] [Algebra C R] [Algebra.Etale C R]

end Core

attribute [instance] IndEtaleQuot.ringC IndEtaleQuot.domC IndEtaleQuot.ringD IndEtaleQuot.algD
  IndEtaleQuot.noeth IndEtaleQuot.prime

section Transport

open Polynomial TensorProduct

variable {R' A : Type} [CommRing R'] [CommRing A] [Algebra R' A]

/-- Adjoining a root preserves ind-étaleness -/
theorem _root_.solution (hA : IndEtale R' A) (g' : R'[X]) :
    letI := (adjoinRootMap (A := A) g').toAlgebra
    IndEtale (AdjoinRoot g') (AdjoinRoot (g'.map (algebraMap R' A))) := by
  classical
  letI : Algebra (AdjoinRoot g') (AdjoinRoot (g'.map (algebraMap R' A))) :=
    (adjoinRootMap g').toAlgebra
  haveI : IsScalarTower R' (AdjoinRoot g') (AdjoinRoot (g'.map (algebraMap R' A))) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change _ = adjoinRootMap g' (AdjoinRoot.of g' r)
      rw [adjoinRootMap_of]
      rfl
  intro T
  choose P hP using fun y : AdjoinRoot (g'.map (algebraMap R' A)) ↦ AdjoinRoot.mk_surjective y
  obtain ⟨R'', h₁, h₂, h₃, f'', hf''⟩ := hA (T.biUnion fun y ↦ (P y).support.image (P y).coeff)
  let G : R'' →ₐ[R'] AdjoinRoot (g'.map (algebraMap R' A)) :=
    (IsScalarTower.toAlgHom R' A (AdjoinRoot (g'.map (algebraMap R' A)))).comp f''
  let F : AdjoinRoot g' ⊗[R'] R'' →ₐ[AdjoinRoot g'] AdjoinRoot (g'.map (algebraMap R' A)) :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) G fun _ _ ↦ Commute.all _ _
  refine ⟨AdjoinRoot g' ⊗[R'] R'', inferInstance, inferInstance, inferInstance, F,
    fun y hy ↦ ?_⟩
  have hof : ∀ a ∈ T.biUnion (fun y ↦ (P y).support.image (P y).coeff), AdjoinRoot.of _ a ∈ F.range := by
    intro a ha
    obtain ⟨r, hr⟩ := (AlgHom.mem_range f'').1 (hf'' a ha)
    refine (AlgHom.mem_range F).2 ⟨1 ⊗ₜ r, ?_⟩
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    change AdjoinRoot.of _ (f'' r) = _
    rw [hr]
  have hroot : AdjoinRoot.root (g'.map (algebraMap R' A)) ∈ F.range := by
    refine (AlgHom.mem_range F).2 ⟨AdjoinRoot.root g' ⊗ₜ 1, ?_⟩
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact adjoinRootMap_root g'
  rw [← hP y, (P y).as_sum_support_C_mul_X_pow, map_sum]
  refine Subalgebra.sum_mem _ fun i hi ↦ ?_
  rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  exact Subalgebra.mul_mem _ (hof _ (Finset.mem_biUnion.2 ⟨y, hy,
    Finset.mem_image_of_mem _ hi⟩)) (Subalgebra.pow_mem _ hroot _)

end Transport

end WeilConjectures.PoincareDuality.Normalization
end

end
