-- Prove2me | solution 1 for NRR.SignedInterval.coe_center
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:49:52.954765+00:00
-- url     : https://prove2.me/submissions/1bd49528-e55e-4661-b632-6010f22cbba7

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval

set_option autoImplicit true
open NRR
open NRR.SignedInterval
namespace NRR.SignedInterval
theorem _root_.solution : ((center : SignedInterval) : ℝ) = 0 := rfl
end NRR.SignedInterval
