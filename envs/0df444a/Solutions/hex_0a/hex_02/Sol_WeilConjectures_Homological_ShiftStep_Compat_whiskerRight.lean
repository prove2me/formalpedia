-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.Compat.whiskerRight
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:31.542738+00:00
-- url     : https://prove2.me/submissions/d381792a-c819-4a83-8b4c-0b0c9ba6570e

import Mathlib
import Theorems.hex_76.hex_c4.Thm_WeilConjectures_Homological_ShiftStep_comp_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.Compat.whiskerRight`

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

/-- Right whiskering preserves compatibility with steps -/
theorem _root_.solution {Φ Φ' : 𝒞 ⥤ 𝒟} {Λ : 𝒟 ⥤ ℰ} {σ : ShiftStep Φ} {σ' : ShiftStep Φ'} (σΛ : ShiftStep Λ) {τ : Φ ⟶ Φ'}
    (h : Compat σ σ' τ) : Compat (σ.comp σΛ) (σ'.comp σΛ) (Functor.whiskerRight τ Λ) := by
  intro K
  simp only [comp_app, Functor.whiskerRight_app, Category.assoc]
  rw [← Λ.map_comp_assoc, h K, Λ.map_comp_assoc]
  congr 1
  exact σΛ.naturality (τ.app K)

end ShiftStep

end WeilConjectures.Homological
end

end
