-- Prove2me | solution 1 for ModelDimension.Near.eventually_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:45:45.877132+00:00
-- url     : https://prove2.me/submissions/57d99b8a-5938-4169-b0e4-1f4c7e8b8c93

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
import Theorems.hex_a5.hex_c5.Thm_ModelDimension_Near_tend_val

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
theorem _root_.solution {h : S} (hh : ψ h ≠ 0) : ∀ᶠ ψ' in closeF V ψ, ψ' h ≠ 0 := by
  filter_upwards [tend_val h (ψ h) hh] with ψ' h1 h0
  rw [h0, zero_sub, Valuation.map_neg] at h1
  exact lt_irrefl _ h1
end ModelDimension.Near
