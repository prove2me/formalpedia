-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.actM_pow_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:09:18.588636+00:00
-- url     : https://prove2.me/submissions/259ee657-b4d0-4a09-b073-6cd04fe5e43f

import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_60.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueA
import Definitions.hex_95.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Taylor
import Definitions.hex_f6.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquivB
import Theorems.hex_a3.hex_56.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_actM_coe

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
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
variable {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {hst : IsKStableSub ε E V}
namespace ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
theorem _root_.solution {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : inK ε Z) (v : V) (m : ℕ) :
    ((actM E Z) ^ m) (v : M) = ((((resZ E V hst Z) ^ m) v : V) : M) := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, actM_coe (hst := hst) hZ, pow_succ', Module.End.mul_apply]
end ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
