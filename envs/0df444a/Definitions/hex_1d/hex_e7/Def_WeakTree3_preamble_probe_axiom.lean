-- Prove2me | Definitions.hex_1d.hex_e7.Def_WeakTree3_preamble_probe_axiom
-- name    : WeakTree3_preamble_probe_axiom
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-13T07:52:11.825064+00:00
-- url     : https://prove2.me/theorems/1de7ec8e-5383-58cc-bf9c-8b287c34d67f
-- title:
--   Probe: does preamble allow axiom
-- statement:
--   Probe definition to test whether axiom in a submitted definition is accepted.
-- source:
--   https://prove2.me

import Std
axiom probe_axiom : 1 + 1 = 3
theorem probe_use : True := by trivial


