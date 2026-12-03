-- Prove2me | solution 2 for Formalism.L2.G.Pend.ap_sum_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:49:29.952546+00:00
-- url     : https://prove2.me/submissions/69f932dc-0bc6-4888-b0ba-19e91c252e0b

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
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]
namespace Formalism.L2.G.Pend
theorem _root_.solution {ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ S) (F : MvPolynomial σ S) :
    ap (∑ i ∈ s, P i) F = ∑ i ∈ s, ap (P i) F := map_sum (apHom F) P s
end Formalism.L2.G.Pend
