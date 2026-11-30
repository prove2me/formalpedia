-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.lagrange_mem_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:11:16.951135+00:00
-- url     : https://prove2.me/submissions/a5220830-64a9-46b1-8493-3088a78bcf47

import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
import Theorems.hex_f7.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_eulerAction_mem_generated
import Theorems.hex_fe.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_aeval_mem_of_stable_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
  {V : Submodule ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (p : ℂ[X]) {f : Fin n → M} (hf : ∀ c, f c ∈ genSub E V) :
    ∀ c, aeval (eeV E) p f c ∈ genSub E V := by
  have := aeval_mem_of_stable_alt (A := eeV E) (G := Submodule.pi Set.univ fun _ => genSub E V)
    (fun x hx => fun c _ => eulerAction_mem_generated (fun c => hx c (Set.mem_univ c)) c) p f (fun c _ => hf c)
  exact fun c => this c (Set.mem_univ c)
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
