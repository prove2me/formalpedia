-- Prove2me | solution 1 for AlgebraicGeometry.isConstructible_connectedComponentIn_fibre_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:59:18.65015+00:00
-- url     : https://prove2.me/submissions/d6dc9c0c-faa3-4ffc-a09a-2bc9f828c48e

import Mathlib
import Theorems.hex_f0.hex_f4.Thm_AlgebraicGeometry_exists_isOpen_connectedComponentIn_fibre_isClopen_of_smooth
import Theorems.hex_57.hex_80.Thm_TopologicalSpace_NoetherianSpace_isConstructible_of_forall_isIrreducible_isClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.isConstructible_connectedComponentIn_fibre_of_smooth`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- $X^0$ is constructible -/
theorem _root_.solution
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] [QuasiCompact f] [IsNoetherian Y] [IsNoetherian X]
    (σ : Y ⟶ X) (hσ : σ ≫ f = 𝟙 Y) :
    Topology.IsConstructible {x : X | x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x))} := by
  refine TopologicalSpace.NoetherianSpace.isConstructible_of_forall_isIrreducible_isClosed _ ?_
  intro Z hZ hZc
  obtain ⟨x, hx⟩ := QuasiSober.sober hZ hZc
  obtain ⟨V, hV, hyV, O, hO, C, hC, hOC⟩ :=
    AlgebraicGeometry.exists_isOpen_connectedComponentIn_fibre_isClopen_of_smooth f σ hσ (f x)
  have hxZ : x ∈ Z := hx.mem
  have hW : ∀ z ∈ Z, z ∈ f ⁻¹' V → f z ∈ V ∩ closure {f x} := by
    intro z hz hzV
    refine ⟨hzV, ?_⟩
    have hsp : x ⤳ z := hx.specializes hz
    exact specializes_iff_mem_closure.mp (hsp.map f.continuous)
  have hxW : f x ∈ V ∩ closure {f x} := ⟨hyV, subset_closure rfl⟩
  by_cases hx0 : x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x))
  · left
    refine ⟨f ⁻¹' V ∩ O, (hV.preimage f.continuous).inter hO,
      ⟨x, ⟨hyV, ((hOC x hxW).1).mp hx0⟩, hxZ⟩, ?_⟩
    rintro z ⟨⟨hzV, hzO⟩, hzZ⟩
    exact ((hOC z (hW z hzZ hzV)).1).mpr hzO
  · right
    intro hsub
    have hxcl := hsub hxZ
    obtain ⟨z, ⟨hzV, hzC⟩, hzE, hzZ⟩ := mem_closure_iff.mp hxcl (f ⁻¹' V ∩ Cᶜ)
      ((hV.preimage f.continuous).inter hC.isOpen_compl)
      ⟨hyV, fun hxC => hx0 (((hOC x hxW).2).mpr hxC)⟩
    exact hzC (((hOC z (hW z hzZ hzV)).2).mp hzE)

end
