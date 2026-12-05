-- Prove2me | Definitions.hex_e8.hex_55.Def_WeilConjectures_Etale_TorsionKillingFinitePushforward
-- name    : WeilConjectures_Etale_TorsionKillingFinitePushforward
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:56.907726+00:00
-- url     : https://prove2.me/theorems/e855b293-9043-579c-a594-da4659246ab7
-- title:
--   Two instances for finite pushforwards
-- statement:
--   - For $i:Z\to X$, the map of free sheaves `tau i` from the final étale object of $Z$ to the pullback of the free sheaf on the final object of $X$ is an isomorphism (instance).
--   - For a finite ring map $R\to S$, $\operatorname{Spec}S\to\operatorname{Spec}R$ is a finite morphism (instance).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5d.hex_be.Def_WeilConjectures_Etale_QuotientTensorPullbackSquares

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Two instances for finite pushforwards -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.TorsionKilling

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The comparison of free sheaves on final étale objects is an isomorphism. Registered as an instance. -/
instance isIso_tau {X Z : Scheme.{u}} (i : Z ⟶ X) : IsIso (GabberAffine.tau i) := by
  unfold GabberAffine.tau
  infer_instance

/-- The spectrum of a finite ring map is a finite morphism. Registered as an instance. -/
instance isFinite_specMap_algebraMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)

end WeilConjectures.Etale.TorsionKilling


