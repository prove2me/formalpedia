-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.coefE_goodK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:30:56.135898+00:00
-- url     : https://prove2.me/submissions/b0893237-ab12-476a-b5bc-c9d9b04456e2

import Definitions.hex_d7.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefDTensActPow
import Definitions.hex_c1.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefETensGrpMul
import Theorems.hex_fd.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_exists_layer_of_mem_genSub
import Theorems.hex_cc.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_exists_norm_actM_pow_le_of_inK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hD : IsDerivedOn ε σ D E)
    {V : Submodule ℂ D} (hVf : FiniteDimensional ℂ V) (hVK : IsKStableSub ε E V)
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : inK ε Z) (r₀ : ℝ) : CoefGood E V Z r₀ := by
  intro v hv
  obtain ⟨k, hk⟩ := exists_layer_of_mem_genSub hD.glRep hVK hv
  obtain ⟨C, -, hC⟩ := exists_norm_actM_pow_le_of_inK hD.glRep hVK hVf hZ k
  refine ⟨fun m => C ^ m * ‖v‖, fun m => hC v hk m, fun s _ => ?_⟩
  have := (Real.summable_pow_div_factorial (C * |s|)).mul_left ‖v‖
  exact this.congr fun m => by rw [mul_pow]; ring
end ReciprocityTheory.ChartRestriction.DS
