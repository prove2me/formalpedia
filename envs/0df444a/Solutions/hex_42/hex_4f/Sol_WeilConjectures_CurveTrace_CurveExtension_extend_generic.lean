-- Prove2me | solution 1 for WeilConjectures.CurveTrace.CurveExtension.extend_generic
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:28.905289+00:00
-- url     : https://prove2.me/submissions/a9b389ef-1e2f-4960-96f1-4c5b6656c7c2

import Mathlib
import Definitions.hex_16.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessCdCurvePoints
import Theorems.hex_f9.hex_0b.Thm_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.CurveExtension.extend_generic`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory AlgebraicGeometry
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.CurveExtension

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} {k : Type} [Field k]
  (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] [SmoothOfRelativeDimension 1 c]

include c in

/-- Rational maps from a smooth curve to a proper scheme extend -/
theorem _root_.solution (d : Y ⟶ Spec (CommRingCat.of k)) [IsProper d]
    (f : Spec X.functionField ⟶ Y) (hf : f ≫ d = genericMap X ≫ c) :
    ∃ g : X ⟶ Y, g ≫ d = c ∧ genericMap X ≫ g = f := by
  let f₀ : X.PartialMap Y := Scheme.PartialMap.ofFromSpecStalk c d f hf
  have hη : genericPoint X ∈ f₀.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
  have : Nonempty f₀.domain.toScheme := ⟨⟨genericPoint X, hη⟩⟩
  have hreg : ∀ x : X, x ∉ Set.range f₀.domain.ι.base →
      IsDiscreteValuationRing (X.presheaf.stalk x) := by
    intro x hx
    apply WeilConjectures.Curve.isDVR_stalk c x
    rcases isClosed_or_eq_genericPoint c x with hc | rfl
    · exact hc
    · exact (hx ⟨⟨genericPoint X, hη⟩, rfl⟩).elim
  obtain ⟨g, hg, hfg⟩ :=
    AlgebraicGeometry.exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk
      c f₀.domain.ι hreg d f₀.hom (Scheme.PartialMap.ofFromSpecStalk_comp _ _ _ _)
  refine ⟨g, hg, ?_⟩
  change X.fromSpecStalk (genericPoint X) ≫ g = f
  rw [← Scheme.Opens.fromSpecStalkOfMem_ι f₀.domain (genericPoint X) hη, Category.assoc, hfg]
  exact Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk _ _ _ _

end WeilConjectures.CurveTrace.CurveExtension
end

end
