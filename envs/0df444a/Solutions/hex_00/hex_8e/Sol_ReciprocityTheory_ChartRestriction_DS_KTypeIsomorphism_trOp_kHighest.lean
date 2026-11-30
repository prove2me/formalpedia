-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.trOp_kHighest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T14:34:10.221403+00:00
-- url     : https://prove2.me/submissions/571f4931-3bd0-48e3-bbdd-9b46885cc241

import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_60.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueA
import Definitions.hex_95.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Taylor
import Definitions.hex_f6.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquivB
import Theorems.hex_3d.hex_b1.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_trOp_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
open Formalism.REAL
variable {n : ℕ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
namespace ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
theorem _root_.solution (ε : Fin n → Bool) (F : Fin n → Fin n → Module.End ℂ V) {Λ : Fin n → ℝ} {w : V}
    (h : KHighest ε F Λ w) : KHighest ε (trOp F) Λ (eV V w) := by
  refine ⟨fun a => ?_, fun a b hab he => ?_⟩
  · rw [trOp_apply, LinearIsometryEquiv.symm_apply_apply, h.1 a, map_smul]
  · rw [trOp_apply, LinearIsometryEquiv.symm_apply_apply, h.2 a b hab he, map_zero]
end ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
