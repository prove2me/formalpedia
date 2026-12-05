-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.le_ker_of_isReduced
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:21.814194+00:00
-- url     : https://prove2.me/submissions/a5cbd021-03ca-409f-8244-594516b4c132

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.le_ker_of_isReduced`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- Maps from reduced schemes kill the ideal of their support -/
theorem _root_.solution {Y Z : Scheme.{u}} (I : Z.IdealSheafData) (g : Y ⟶ Z) [IsReduced Y]
    (hg : Set.range g ⊆ I.support) : I ≤ g.ker := by
  unfold Scheme.Hom.ker
  refine Scheme.IdealSheafData.le_ofIdeals_iff.2 fun U x hx ↦ ?_
  rw [RingHom.mem_ker]
  apply eq_zero_of_basicOpen_eq_bot
  rw [← Scheme.preimage_basicOpen]
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · exfalso
    have h1 := Scheme.IdealSheafData.mem_support_iff.1 (hg ⟨y, rfl⟩) U
    rw [Scheme.mem_zeroLocus_iff] at h1
    exact h1 x hx hy
  · simp at hy

variable {V' V : Scheme.{0}} (h : V' ⟶ V) [IsIntegralHom h] [UniversallyInjective h]
  [Surjective h]

end WeilConjectures.TraceFormula.Finiteness
end

end
