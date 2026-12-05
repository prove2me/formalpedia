-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.CompatAt.inv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:01.126493+00:00
-- url     : https://prove2.me/submissions/8aabb0df-00e9-49cd-9b49-ed675bc71605

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.CompatAt.inv`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

variable {𝒞 𝒟 ℰ ℱ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] [Category* ℱ]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [HasShift ℰ ℤ] [HasShift ℱ ℤ]

namespace ShiftStep

/-- Inverses of maps compatible at an object are compatible -/
theorem _root_.solution {Φ Ψ : 𝒞 ⥤ 𝒟} {σ : ShiftStep Φ} {σ' : ShiftStep Ψ} {K : 𝒞}
    {f : Φ.obj (K⟦(1 : ℤ)⟧) ⟶ Ψ.obj (K⟦(1 : ℤ)⟧)} {g : Φ.obj K ⟶ Ψ.obj K} [IsIso f] [IsIso g]
    (h : CompatAt σ σ' K f g) : CompatAt σ' σ K (inv f) (inv g) := by
  unfold CompatAt at *
  rw [← cancel_epi f, IsIso.hom_inv_id_assoc, reassoc_of% h, ← Functor.map_comp, IsIso.hom_inv_id]
  simp

end ShiftStep

end WeilConjectures.Homological
end

end
