-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.UnitB.vec_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:17:24.193295+00:00
-- url     : https://prove2.me/submissions/8dac4c86-a8df-40f6-a3ed-e45442ad88bc

import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Definitions.hex_f7.hex_5b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeD
import Theorems.hex_40.hex_6e.Thm_Formalism_REAL_indefinite_unitary_inv_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UnitB
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.UnitB
theorem _root_.solution {x : Matrix (Fin n) (Fin n) ℂ} (hx : x ∈ UJset ε) {b : Fin n → ℂ}
    (h : ∀ ξ, ∑ c, x ξ c * b c = 0) : b = 0 := by
  have hxb : x *ᵥ b = 0 := funext fun ξ => h ξ
  have hL := (Formalism.REAL.indefinite_unitary_inv_closed n ε x hx).2
  calc b = (Formalism.REAL.Jm ε * xᴴ * Formalism.REAL.Jm ε * x) *ᵥ b := by rw [hL, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, hxb, Matrix.mulVec_zero]
end ReciprocityTheory.ChartRestriction.DS.UnitB
