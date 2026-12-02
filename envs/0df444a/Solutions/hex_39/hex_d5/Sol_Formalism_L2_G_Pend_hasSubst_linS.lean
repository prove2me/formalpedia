-- Prove2me | solution 1 for Formalism.L2.G.Pend.hasSubst_linS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:36:24.846865+00:00
-- url     : https://prove2.me/submissions/02d75844-9c08-447b-b11b-dcdf17dff5c7

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] {K : Type} [Field K] [Algebra K S]
variable (Lk : σ → σ → K)
namespace Formalism.L2.G.Pend
theorem _root_.solution : MvPowerSeries.HasSubst (linS Lk) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun x => by
    unfold linS
    rw [map_sum]
    exact Finset.sum_eq_zero fun y _ => by rw [map_mul, MvPowerSeries.constantCoeff_X, mul_zero]
end Formalism.L2.G.Pend
