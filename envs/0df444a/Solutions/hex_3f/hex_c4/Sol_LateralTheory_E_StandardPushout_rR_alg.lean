-- Prove2me | solution 1 for LateralTheory.E.StandardPushout.rR_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:59:50.256376+00:00
-- url     : https://prove2.me/submissions/cd55dbe4-d568-4d05-84d5-dc23fc2b0c2e

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_c4.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_StdPBPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.StandardPushout
variable {S : Type} [CommRing S] (f g : S)
namespace LateralTheory.E.StandardPushout
theorem _root_.solution (s : S) : LateralTheory.E.t_E1Cut.rR f g (algebraMap S _ s) = algebraMap S _ s :=
  IsLocalization.Away.awayToAwayLeft_eq g f s
end LateralTheory.E.StandardPushout
