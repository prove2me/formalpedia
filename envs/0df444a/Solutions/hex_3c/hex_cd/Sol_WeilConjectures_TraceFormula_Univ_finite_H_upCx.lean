-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Univ.finite_H_upCx
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T15:42:20.192568+00:00
-- url     : https://prove2.me/submissions/3d48bb71-88fd-41a0-9ad1-e462a7e03d4d

import Mathlib
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Univ.finite_H_upCx`

Elementary (the universe lift of a complex has the same cohomology); no published statement was used. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open Matrix TensorProduct

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model

universe u u' v v' w w'

section Up

variable {R : Type} [CommRing R]

/-- The cohomology of `upCx L` is that of `L`: finiteness transfers. -/
theorem _root_.solution (L : Cx.{0, w} R) (i : ℕ) (h : Finite (L.H i)) : Finite ((upCx L).H i) := by
  refine Finite.of_surjective (fun x : L.H i ↦ Quotient.liftOn x
    (fun z ↦ (upCx L).cls (⟨z.1, z.2⟩ : (upCx L).cyc i)) fun a b hab ↦ ?_) fun y ↦ ?_
  · change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    have : a - b ∈ L.bdIn i := (Submodule.Quotient.eq _).mp (Quotient.sound hab)
    cases i with
    | zero => exact this
    | succ i =>
      obtain ⟨y, hy⟩ := this
      exact ⟨y, hy⟩
  · obtain ⟨z, rfl⟩ := (upCx L).cls_surjective i y
    exact ⟨L.cls ⟨z.1, z.2⟩, rfl⟩

end Up

end WeilConjectures.TraceFormula.Univ
