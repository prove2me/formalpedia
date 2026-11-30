-- Prove2me | solution 1 for NRR.SignedInterval.continuous_vertical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:52:50.444704+00:00
-- url     : https://prove2.me/submissions/279d6d32-f088-45c4-b9d0-fe286a70ae58

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval

set_option autoImplicit true
open NRR
open NRR.SignedInterval
namespace NRR.SignedInterval
theorem _root_.solution {X : Type*} [TopologicalSpace X] (x : X) :
    Continuous (vertical X x) :=
  continuous_const.prodMk continuous_id
end NRR.SignedInterval
