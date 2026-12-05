-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_frame_descG
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:53.145163+00:00
-- url     : https://prove2.me/submissions/35d6cb8b-9f03-467c-9115-eaeaf438370e

import Mathlib
import Definitions.hex_08.hex_5c.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineHeavy
import Theorems.hex_78.hex_6a.Thm_WeilConjectures_TraceFormula_Finiteness_IsFrame_of_cover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_frame_descG`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {θ : Z ≅ SpecR R}
  {L : SmallEtaleAbelianSheaf Z} {M₀ : Type u} [AddCommGroup M₀] [Finite M₀]
  [Fintype (AddAut M₀)] [DecidableEq (AddAut M₀)]
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S]
  {x : M₀ →+ Γs L (obj θ S)}

variable [Module.FaithfullyFlat R S]

/-- A frame descends along a faithfully flat étale cover -/
theorem _root_.solution (hx : IsFrame x) :
    ∃ z : M₀ →+ Γs L (obj θ (Cf hx)), IsFrame z ∧ frRes z (pf hx) = zS hx := by
  have hcov := range_pf hx
  have hglue : ∀ m, ∃ σ : Γs L (obj θ (Cf hx)), L.obj.map (pf hx).op σ = zS hx m := fun m ↦
    exists_glue_single L (pf hx) hcov (zS hx m) fun Y a b hab ↦
      DFunLike.congr_fun (zS_compat hx a b hab) m
  choose z0 hz0 using hglue
  let z : M₀ →+ Γs L (obj θ (Cf hx)) :=
    { toFun := z0
      map_zero' := eq_of_single L (pf hx) hcov (by rw [hz0, map_zero, map_zero])
      map_add' m m' := eq_of_single L (pf hx) hcov (by rw [hz0, map_add, map_add, hz0, hz0]) }
  have hz : frRes z (pf hx) = zS hx := by
    ext m
    exact hz0 m
  refine ⟨z, ?_, hz⟩
  refine IsFrame.of_cover z (fun _ : PUnit.{1} ↦ pf hx) (fun w ↦ ⟨⟨⟩, ?_⟩) fun _ ↦ ?_
  · rw [hcov]; trivial
  · rw [hz]; exact isFrame_zS hx

end WeilConjectures.TraceFormula.Finiteness
end

end
