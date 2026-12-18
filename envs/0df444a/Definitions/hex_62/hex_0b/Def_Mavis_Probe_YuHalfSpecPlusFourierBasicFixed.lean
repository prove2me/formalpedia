-- Prove2me | Definitions.hex_62.hex_0b.Def_Mavis_Probe_YuHalfSpecPlusFourierBasicFixed
-- name    : Mavis_Probe_YuHalfSpecPlusFourierBasicFixed
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T02:12:58.44937+00:00
-- url     : https://prove2.me/theorems/620bf295-66ec-5206-a1af-03ce7e959ebd
-- title:
--   Probe: the trimmed YuQ9 spec provider with the YuHalf spec card and the Fourier basic card
-- statement:
--   Instrumentation card. The body opens the namespace YuQ9.Spec and declares a trivial proposition, so the card compiles if and only if the namespace resolves inside the given import closure; the import list is the whole experiment. This closure pairs the trimmed YuQ9 specification provider with the YuHalf specification card and the Fourier basic card, the two cards the peer campaign relies on, and is the corrected form of an earlier probe of mine that opened a namespace without importing its provider.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_ad.hex_2c.Def_YuQ9_SpecLite
import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic

open YuQ9.Spec

/-- Probe: the import list is the whole experiment; the body is trivial. -/
def probeYuHalfSpecPlusFourierBasicFixed : Prop := True


