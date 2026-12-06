-- Prove2me | Definitions.hex_d3.hex_df.Def_RNotes_PartI_Chapter03_RRUnitBridgeProof
-- name    : RNotes_PartI_Chapter03_RRUnitBridgeProof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:18:12.462615+00:00
-- url     : https://prove2.me/theorems/d3dffa04-3df8-5a03-91bc-f8ca082e0240
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.RRUnitBridgeProof
-- statement:
--   Support module `RNotes.PartI.Chapter03.RRUnitBridgeProof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.RRUnitBridgeProof of the rnote repository at 70aab5fc.

import Definitions.hex_a4.hex_f5.Def_RNotes_PartI_Chapter03_RRUnitBridge
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# RRUnitBridge proof via existing continuant machinery

This file provides the proof of RRUnitBridge using the existing
Fapprox_tendsto_H_div_G and H_div_G_ofReal_eq_rrUnit theorems.
-/

namespace RNotes.PartI.Chapter03.RRUnitBridge

open Filter
open scoped Topology
open RNotes.PartI.Chapter03
open RNotes.PartI.Chapter03.RRConvergentBridge

/-- Proof of RRUnitBridge via Fapprox_tendsto_H_div_G and H_div_G_ofReal_eq_rrUnit. -/
theorem rrUnitBridge_proved : RRUnitBridge := by
  exact RNotes.PartI.Chapter03.RRUnitBridge.RRUnitBridge_proved

end RNotes.PartI.Chapter03.RRUnitBridge


