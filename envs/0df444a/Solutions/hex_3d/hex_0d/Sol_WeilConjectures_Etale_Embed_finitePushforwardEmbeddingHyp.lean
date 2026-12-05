-- Prove2me | solution 1 for WeilConjectures.Etale.Embed.finitePushforwardEmbeddingHyp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:26:14.910392+00:00
-- url     : https://prove2.me/submissions/500dadfb-8faf-4add-9995-33455585fab1

import Mathlib
import Definitions.hex_20.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSections
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_StalkInjectivitySpreadHeavy2
import Definitions.hex_c2.hex_91.Def_WeilConjectures_Etale_StalkwiseInjectivityHeavy
import Theorems.hex_c4.hex_17.Thm_WeilConjectures_Etale_Embed_exists_finset_of_local
import Theorems.hex_cf.hex_2a.Thm_WeilConjectures_Etale_Embed_exists_point_embedding

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Embed.finitePushforwardEmbeddingHyp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.Embed

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [CommRing A]

/-- Constructible torsion sheaves on a noetherian affine scheme embed into finite pushforwards -/
theorem _root_.solution [IsNoetherianRing A] : HenselPair.FinitePushforwardEmbeddingHyp A := by
  classical
  intro G hG
  let ι := Σ d : HenselPair.FinitePushforwardDatum A, (G ⟶ d.sheaf)
  have hloc : ∀ x : PrimeSpectrum A, ∃ i : ι, ∃ f : A, f ∉ x.asIdeal ∧
      ∀ y : PrimeSpectrum A, x.asIdeal ≤ y.asIdeal → f ∉ y.asIdeal → InjOver i.2 y := by
    intro x
    obtain ⟨d, χ, hχ⟩ := exists_point_embedding hG x
    obtain ⟨O, hO, hxO, hspread⟩ := injOver_spread hG χ hχ
    obtain ⟨_, ⟨f, rfl⟩, hxf, hfO⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxO hO
    exact ⟨⟨d, χ⟩, f, hxf, fun y hxy hfy ↦
      hspread y (hfO hfy) ((PrimeSpectrum.le_iff_specializes x y).1 hxy)⟩
  obtain ⟨s, hs⟩ := exists_finset_of_local (fun (i : ι) y ↦ InjOver i.2 y) hloc
  let e := s.equivFin
  refine embedsInFinitePushforwards_of_family (fun l ↦ (e.symm l).1.1) (fun l ↦ (e.symm l).1.2)
    fun x ↦ ?_
  obtain ⟨i, hi, hx⟩ := hs x
  refine ⟨e ⟨i, hi⟩, ?_⟩
  rw [Equiv.symm_apply_apply]
  exact hx

end WeilConjectures.Etale.Embed
end

end
