-- Prove2me | solution 1 for WeilConjectures.Etale.exists_stage_rsl
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:54:03.700875+00:00
-- url     : https://prove2.me/submissions/2afb5e14-18d4-4ed2-ad91-32a8d29f88b0

import Mathlib
import Theorems.hex_9d.hex_03.Thm_WeilConjectures_Etale_exists_stage_of_relStepConclusionAt
import Theorems.hex_2e.hex_30.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_stage
import Theorems.hex_8e.hex_e7.Thm_WeilConjectures_Etale_rsl_stage_facts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_stage_rsl`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale

/-- The relative step over the strict henselization descends to an étale neighbourhood -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W] {W₀ : Scheme.{0}}
    (j₀ : W₀ ⟶ W) [AlgebraicGeometry.Etale j₀] [IsAffine W₀] (w₀ : W₀) {Ω : Type} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of B)) (ν : ℕ)
    (hSL : RelStepConclusionAt ℓ D e j₀ (algebraMap B (OSh s)) ν w₀) :
    ∃ (i : I₀ s) (U : Scheme.{0}) (j : U ⟶ bcW₀ D e j₀ (RSL.phi s i))
      (_ : AlgebraicGeometry.Etale j) (u : U),
      IsAffine U ∧ pullback.fst j₀ _ (j u) = w₀ ∧
      (∃ y : Spec (.of (OSh s)),
        Spec.map (CommRingCat.ofHom ((RSL.coc s).ι.app (Opposite.op i)).hom) y =
          bcPi D e j₀ (RSL.phi s i) (j u)) ∧
      (∀ q, q ≠ 2 → (smallEtalePullback (Spec.map (RSL.psi s i))).map
          ((bcHigher D e (RSL.phi s i) q).map (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s i)) j ν)) = 0) ∧
      ∃ (α : (smallEtalePullback (Spec.map (RSL.psi s i))).obj
            ((bcHigher D e (RSL.phi s i) 2).obj (shriekGen ℓ (j ≫ bcJ₀ D e j₀ (RSL.phi s i)) ν)) ⟶
          (smallEtalePullback (Spec.map (RSL.psi s i))).obj
            (shriekGen ℓ (𝟙 (Spec (.of ((RSL.Rf s).obj (Opposite.op i))))) ν))
        (β : (smallEtalePullback (Spec.map (RSL.psi s i))).obj
            (shriekGen ℓ (𝟙 (Spec (.of ((RSL.Rf s).obj (Opposite.op i))))) ν) ⟶
          (smallEtalePullback (Spec.map (RSL.psi s i))).obj
            ((bcHigher D e (RSL.phi s i) 2).obj (shriekGen ℓ (bcJ₀ D e j₀ (RSL.phi s i)) ν))),
        Mono β ∧ α ≫ β = (smallEtalePullback (Spec.map (RSL.psi s i))).map
          ((bcHigher D e (RSL.phi s i) 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s i)) j ν)) := by
  have H := exists_stage_of_relStepConclusionAt ℓ D e j₀ w₀ ν (RSL.Rf s) (RSL.phi s)
    (fun a ↦ (rsl_stage_facts s).1 a) (RSL.isColimitCoc s) (algebraMap B (OSh s))
    (rsl_stage_facts s).2.1 (fun i q ↦ isIso_higherShriekBaseChange_stage D e s i q) hSL
  obtain ⟨i, U, j, hj, u, hU, hpt, hy, h01, hfac⟩ := H
  have e1 : Spec.map (CommRingCat.ofHom ((RSL.coc s).ι.app (Opposite.op i)).hom) =
      Spec.map (RSL.psi s i) := rfl
  rw [e1] at h01 hfac
  exact ⟨i, U, j, hj, u, hU, hpt, hy, h01, hfac⟩

end WeilConjectures.Etale
end

end
