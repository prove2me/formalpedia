-- Prove2me | solution 1 for ModelDimension.Near.Tend.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:45:35.096022+00:00
-- url     : https://prove2.me/submissions/d4725e8a-2c1e-4cab-bdd2-7a4898332f81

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
theorem _root_.solution {a a' : (S →+* K) → K} {b b' : K} (h : Tend V ψ a b) (h' : Tend V ψ a' b') :
    Tend V ψ (fun ψ' => a ψ' + a' ψ') (b + b') := by
  intro c hc
  filter_upwards [h c hc, h' c hc] with ψ' h1 h2
  have e : a ψ' + a' ψ' - (b + b') = (a ψ' - b) + (a' ψ' - b') := by ring
  rw [e]
  exact Valuation.map_add_lt _ h1 h2
end Tend
end ModelDimension.Near
