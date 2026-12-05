-- Prove2me | solution 1 for WeilConjectures.Etale.exists_locallyProjective_model_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:18.067379+00:00
-- url     : https://prove2.me/submissions/3b7e6a36-38e8-4a08-b3c8-ddc0fc874457

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Theorems.hex_9a.hex_08.Thm_WeilConjectures_Etale_exists_finite_locallyProjective_model

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_locallyProjective_model_of_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.PoincareDuality.FundSucc

namespace WeilConjectures.Etale

private theorem v7c_locallyProjective_of_finite (K : Type) [Field K] {Xb C T : Scheme.{0}}
    (g : Xb ⟶ T) [IsProper g] (hproj : LocallyProjective K g) (c : C ⟶ Xb)
    [IsFinite c] : LocallyProjective K (c ≫ g) := by
  intro x
  obtain ⟨A, _, _, _, u, _, N, jP, _, hx, hj⟩ := hproj x
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let ζ : pullback u (c ≫ g) ⟶ pullback u g :=
    pullback.lift (pullback.fst u (c ≫ g)) (pullback.snd u (c ≫ g) ≫ c)
      (by rw [pullback.condition, Category.assoc])
  have hζ₁ : ζ ≫ pullback.fst u g = pullback.fst u (c ≫ g) := pullback.lift_fst _ _ _
  have hζ₂ : ζ ≫ pullback.snd u g = pullback.snd u (c ≫ g) ≫ c := pullback.lift_snd _ _ _
  have hsq : IsPullback (pullback.snd u (c ≫ g)) ζ c (pullback.snd u g) :=
    IsPullback.of_bot (by rw [hζ₁]; exact (IsPullback.of_hasPullback u (c ≫ g)).flip)
      hζ₂.symm (IsPullback.of_hasPullback u g).flip
  have : IsFinite ζ := MorphismProperty.of_isPullback hsq inferInstance
  have : IsProper (ζ ≫ pullback.fst u g) := by
    rw [hζ₁]
    infer_instance
  obtain ⟨m, ιZ, hZ, hZπ⟩ :=
    exists_closedImmersion_PN_of_finite (pullback.fst u g) ζ N jP hj
  have : IsClosedImmersion ιZ := hZ
  refine ⟨A, inferInstance, inferInstance, inferInstance, u, inferInstance, m, ιZ, hZ, hx, ?_⟩
  rw [hZπ, hζ₁]

/-- A quasi-finite separated morphism into a locally projective one has a locally projective model -/
theorem _root_.solution (K : Type) [Field K] {X P T : Scheme.{0}}
    (s : P ⟶ Spec (.of K)) [LocallyOfFiniteType s] (h : X ⟶ P) [LocallyQuasiFinite h]
    [LocallyOfFiniteType h] [IsSeparated h] [QuasiCompact h] [IsReduced X]
    (p : P ⟶ T) [IsProper p] (hp : LocallyProjective K p) :
    ∃ c : Model (h ≫ p), LocallyProjective K c.p := by
  obtain ⟨m, hm, -⟩ := exists_finite_locallyProjective_model K s h
  have : IsFinite m.p := hm
  refine ⟨{ P := m.P, j := m.j, p := m.p ≫ p, fac := by rw [← Category.assoc, m.fac] }, ?_⟩
  exact v7c_locallyProjective_of_finite K p hp m.p

end WeilConjectures.Etale
end

end
