-- Prove2me | solution 1 for WeilConjectures.Etale.isLocallySurjective_divMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:53:02.84616+00:00
-- url     : https://prove2.me/submissions/7a2d1ef8-b47b-4d4d-905c-70a585b74e11

import Mathlib
import Theorems.hex_18.hex_ba.Thm_WeilConjectures_Etale_exists_local_lift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isLocallySurjective_divMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X]

variable {k : Type} [Field k] [IsSepClosed k] (c : X ⟶ Spec (CommRingCat.of k))
  [SmoothOfRelativeDimension 1 c]

attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg

include c in

/-- The divisor map of a smooth curve is locally surjective -/
theorem _root_.solution :
    Presheaf.IsLocallySurjective (Scheme.smallEtaleTopology X) (divMap c).hom where
  imageSieve_mem {V} φ := by
    choose U hU hne B ψ hψ hdom f hf using fun w ↦ exists_chart c V w
    have hded : ∀ w, IsDedekindDomain (B w) := fun w ↦ by
      have := isDedekindDomain_affine c (hU w)
      let := (ψ w).hom.toAlgebra
      have : Algebra.Etale Γ(X, U w) (B w) := hψ w
      exact Curve.isDedekindDomain_of_etale' (A := Γ(X, U w))
    let d : V.left → ChartData X := fun w ↦ ⟨U w, hU w, hne w, B w, ψ w, hψ w, hdom w, hded w⟩
    choose v hv using hf
    choose s hs hsP y hy using fun w ↦
      exists_local_lift c (d w) ((Dq c).obj.map (f w).op φ) (v w).asIdeal
    refine mem_smallEtaleTopology_of_jointly_surjective _ (fun w ↦ ((d w).away (hs w)).obj)
      (fun w ↦ (d w).awayMap (hs w) ≫ f w) (fun w ↦ ⟨y w, ?_⟩) ?_
    · rw [hy w, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    · refine Set.eq_univ_of_forall fun w ↦ Set.mem_iUnion.2 ⟨w, ?_⟩
      obtain ⟨Q, hQ⟩ : (v w) ∈ Set.range (PrimeSpectrum.comap
          (algebraMap (d w).B (Localization.Away (s w)))) := by
        rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (s w)) (s w)]
        exact hsP w
      refine ⟨Q, ?_⟩
      change (((d w).awayMap (hs w)).left ≫ (f w).left) Q = w
      rw [Scheme.Hom.comp_apply]
      change (f w).left (PrimeSpectrum.comap (algebraMap (d w).B (Localization.Away (s w))) Q) = w
      rw [hQ]
      exact hv w

end WeilConjectures.Etale
end

end
