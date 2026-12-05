-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isFrobPow_spec
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:08:45.13737+00:00
-- url     : https://prove2.me/submissions/ef38182f-4e20-47a0-b584-574ba1504c30

import Mathlib
import Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isFrobPow_spec`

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

variable (p : ℕ) [Fact p.Prime]

variable {p}

variable (p)

/-- The Frobenius of an affine scheme -/
theorem _root_.solution (N : ℕ) (C : Type) [CommRing C] [CharP C p] (ψ : ZMod p →+* C) :
    IsFrobPow p N (Spec.map (CommRingCat.ofHom ψ))
      (Spec.map (CommRingCat.ofHom (iterateFrobenius C p N))) := by
  refine ⟨?_, fun B _ _ _ x _ ↦ ?_⟩
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext z
    simp only [RingHom.coe_comp, Function.comp_apply, iterateFrobenius_def, ← map_pow,
      ZMod.pow_card_pow]
  · rw [← Spec.map_preimage x, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext y
    change (iterateFrobenius B p N) ((Spec.preimage x).hom y) =
      (Spec.preimage x).hom ((iterateFrobenius C p N) y)
    rw [iterateFrobenius_def, iterateFrobenius_def, map_pow]

variable {p}

end WeilConjectures.TraceFormula.Finiteness
end

end
