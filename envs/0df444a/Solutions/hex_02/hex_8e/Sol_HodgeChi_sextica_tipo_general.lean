-- Prove2me | solution 1 for HodgeChi.sextica_tipo_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:10:19.337342+00:00
-- url     : https://prove2.me/submissions/be98a57a-a11e-4716-b1e7-a6905cc7d3f8

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution : 2 ≤ pg 5 3 := by decide
end HodgeChi
