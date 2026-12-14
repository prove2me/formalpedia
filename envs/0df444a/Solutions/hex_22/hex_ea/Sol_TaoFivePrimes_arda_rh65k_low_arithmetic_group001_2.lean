-- Prove2me | solution 2 for TaoFivePrimes.arda_rh65k_low_arithmetic_group001
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:54:31.569114+00:00
-- url     : https://prove2.me/submissions/13395874-4448-4b0f-b2a1-d40a19327ddc

import Definitions.hex_6d.hex_60.Def_ArdaRH65K_LowData001
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (RS5.bandOK RH65K_Low_0008.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0008.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0009.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0009.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0010.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0010.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0011.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0011.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0012.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0012.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0013.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0013.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0014.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0014.samples = 127) ∧
    (RS5.bandOK RH65K_Low_0015.samples = true ∧ RS5.chgBy RS5.Sample.pos RH65K_Low_0015.samples = 127) := by
  first | rfl | decide
