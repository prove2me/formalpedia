-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.surjective_SpecMap_of_isPurelyInsepFactor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:28.283747+00:00
-- url     : https://prove2.me/submissions/2011c56e-7081-43e0-a22d-be67577ff5ad

import Mathlib
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.surjective_SpecMap_of_isPurelyInsepFactor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false

section Spec

variable {C D : CommRingCat.{u}} {β : C ⟶ D}

/-- Purely inseparable finite maps are surjective on spectra -/
theorem _root_.solution (hβ : IsPurelyInsepFactor β) :
    Surjective (Spec.map β) := by
  obtain ⟨hfin, hinj, -⟩ := hβ
  let _ : Algebra C D := β.hom.toAlgebra
  have : Module.Finite C D := hfin
  refine ⟨fun P ↦ ?_⟩
  have : P.asIdeal.IsPrime := P.isPrime
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := D) P.asIdeal ⊥
    (by
      intro x hx
      have : β x = 0 := hx
      rw [(injective_iff_map_eq_zero _).1 hinj x this]
      exact zero_mem _)
  exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hQP⟩

end Spec

end WeilConjectures.TraceFormula.Finiteness
end

end
