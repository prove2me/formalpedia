-- Prove2me | solution 1 for ModelDimension.Near.Tend.cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:22:46.923753+00:00
-- url     : https://prove2.me/submissions/7c3bebcf-f74f-48a9-9f5e-7de553dcae81

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open Formalism.L2.Pj Filter Topology
variable (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K] [Algebra V K]
  [IsFractionRing V K] {S : Type} [CommRing S] (ψ : S →+* K)
variable {V ψ}
namespace ModelDimension.Near
namespace Tend
theorem _root_.solution {a : (S →+* K) → K} {b : V} (h : Tend V ψ a (algebraMap V K b)) :
    ∀ᶠ ψ' in closeF V ψ, ∃ b' : V, algebraMap V K b' = a ψ' ∧ b' - b ∈ IsLocalRing.maximalIdeal V := by
  filter_upwards [h 1 one_ne_zero] with ψ' h1
  rw [map_one] at h1
  have hint : a ψ' - algebraMap V K b ∈ (algebraMap V K).range := by
    apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro w
    have hw : w = IsDiscreteValuationRing.maximalIdeal V := by
      apply IsDedekindDomain.HeightOneSpectrum.ext
      exact IsLocalRing.eq_maximalIdeal (w.isPrime.isMaximal w.ne_bot)
    rw [hw]
    exact le_of_lt h1
  obtain ⟨y, hy⟩ := hint
  refine ⟨b + y, by rw [map_add, hy, add_sub_cancel], ?_⟩
  rw [add_sub_cancel_left]
  have h3 : valV V (algebraMap V K y) < 1 := by
    rw [hy]
    exact h1
  exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ y).mp h3
end Tend
end ModelDimension.Near
