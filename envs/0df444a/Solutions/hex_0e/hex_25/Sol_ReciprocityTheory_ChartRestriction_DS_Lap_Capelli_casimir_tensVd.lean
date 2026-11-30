-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Capelli.casimir_tensVd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T12:12:24.121924+00:00
-- url     : https://prove2.me/submissions/9ba9d409-5ea9-46ef-8bd8-b065384d0534

import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
import Definitions.hex_22.hex_cd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Tensor
import Theorems.hex_0e.hex_9d.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_tensVd_apply__aa8645d80a11
import Theorems.hex_2f.hex_a5.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_eeVd_apply__ec28e3696ecf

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
open ReciprocityTheory.ChartRestriction.DS
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
theorem _root_.solution {n : ℕ} (E : Fin n → Fin n → Module.End ℂ M) (f : Fin n → M) :
    casimir (tensVd E) f = (fun d => casimir E (f d)) + ((n : ℂ) • f + (2 : ℂ) • eeVd E f) := by
  funext e
  simp only [casimir, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, tensVd_apply', map_sub,
    Pi.add_apply, Pi.smul_apply, eeVd_apply', Finset.sum_sub_distrib]
  simp only [apply_ite (E _ _), map_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hx : ∀ g : Fin n → Fin n → M, (∑ x, ∑ x_1, if e = x then g x x_1 else 0) = ∑ x_1, g e x_1 := by
    intro g
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [hx]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul, two_smul]
  abel
end ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
