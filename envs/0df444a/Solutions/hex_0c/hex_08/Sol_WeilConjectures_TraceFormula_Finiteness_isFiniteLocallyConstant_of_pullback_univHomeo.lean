-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isFiniteLocallyConstant_of_pullback_univHomeo
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:06:37.355929+00:00
-- url     : https://prove2.me/submissions/4598facb-a396-465b-ace5-b57aa3b3d71a

import Mathlib
import Theorems.hex_be.hex_d9.Thm_WeilConjectures_TraceFormula_Finiteness_isFiniteLocallyConstant_of_forall

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isFiniteLocallyConstant_of_pullback_univHomeo`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Descent

variable {V' V : Scheme.{u}} (h : V' ⟶ V) [IsIntegralHom h] [UniversallyInjective h]
  [Surjective h]

/-- Local constancy descends along universal homeomorphisms -/
theorem _root_.solution (hL : EtaleLocalLiftHyp h)
    (G : SmallEtaleAbelianSheaf V)
    (hG : IsFiniteLocallyConstant ((smallEtalePullback h).obj G)) :
    IsFiniteLocallyConstant G := by
  obtain ⟨P⟩ := hG
  refine isFiniteLocallyConstant_of_forall G fun v ↦ ?_
  obtain ⟨v', rfl⟩ := h.surjective v
  obtain ⟨j, u', hu'⟩ := P.cover.exists_eq v'
  have hE : Etale (P.cover.f j) := P.cover.map_prop j
  obtain ⟨U, f, hf, φ, hφ, w, hw⟩ := hL (P.cover.f j) hE u'
  have : IsIntegralHom (pullback.fst f h) :=
    MorphismProperty.pullback_fst (P := @IsIntegralHom) _ _ inferInstance
  have : UniversallyInjective (pullback.fst f h) :=
    MorphismProperty.pullback_fst (P := @UniversallyInjective) _ _ inferInstance
  have : Surjective (pullback.fst f h) :=
    MorphismProperty.pullback_fst (P := @Surjective) _ _ inferInstance
  refine ⟨U, f, hf, P.coefficient j, P.coefficient_finite j, ⟨pullback.fst f h w, ?_⟩,
    ⟨isoConstOfPullback (pullback.fst f h) _ _
      (isoConstPullbackFst h f (P.cover.f j) φ hφ G _ (P.pullbackIso j))⟩⟩
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
    ← hφ, Scheme.Hom.comp_apply, hw, hu']

end Descent

end WeilConjectures.TraceFormula.Finiteness
end

end
