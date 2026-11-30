-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.cartan_difference_apply_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:25:04.987445+00:00
-- url     : https://prove2.me/submissions/b29c39f7-5d50-42d7-bdf4-b7fffb27c83e

import Definitions.hex_3c.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorCoeffSuccIndex
import Definitions.hex_34.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CommPow
import Definitions.hex_04.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorFactorMemWeightSpace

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution (E : GLOps n K V) (a b : Fin n) (ν : Fin n → ℤ) (x : V) (hx : x ∈ weightSp E ν) :
    (E a a - E b b) x = ((ν a : K) - (ν b : K)) • x := by
  have hw : ∀ c, E c c x = (ν c : K) • x := fun c => by
    have h := (Submodule.mem_iInf _).1 hx c
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero] at h
    exact h
  rw [LinearMap.sub_apply, hw a, hw b, sub_smul]
end Formalism.MainNotions.G.ExtremalProjector
