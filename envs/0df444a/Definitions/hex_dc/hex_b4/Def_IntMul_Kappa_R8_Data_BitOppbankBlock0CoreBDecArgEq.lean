-- Prove2me | Definitions.hex_dc.hex_b4.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreBDecArgEq
-- name    : IntMul_Kappa_R8_Data_BitOppbankBlock0CoreBDecArgEq
-- status  : Definition
-- author  : @Ethan Cheung Wang
-- created : 2026-11-15T17:34:53.221203+00:00
-- url     : https://prove2.me/theorems/dcb4d87f-51c5-4a13-bd52-39f3599ae97e
-- title:
--   Block-0 argument lists equal pack projections
-- statement:
--   # Block-0 argument lists equal pack projections
--
--   The left and right argument lists equal the corresponding projections of the gate pack. Prefix / block-0 helper only; not a full-word W1F certificate.
--
--   ## Formalization Note
--
--   Lean definition name: `IntMul_Kappa_R8_Data_BitOppbankBlock0CoreBDecArgEq`.
-- source:
--   IntMul Kappa R8 Bit Oppbank FormalOK: IntMul_Kappa_R8_Data_BitOppbankBlock0CoreBDecArgEq split. Prefix / block-0 helper only; not a full-word W1F certificate.

import Definitions.hex_19.hex_9f.Def_IntMul_Kappa_R8_Data_BitOppbankGenF
import Definitions.hex_01.hex_4f.Def_IntMul_Kappa_R8_Data_BitOppbankLab1
import Definitions.hex_97.hex_df.Def_IntMul_Kappa_R8_Data_BitOppbankQHNetRecR
import Definitions.hex_19.hex_a4.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreAData
import Definitions.hex_f0.hex_5d.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreABits
import Definitions.hex_f7.hex_bf.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreACopy
import Definitions.hex_73.hex_52.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreALeaf
import Definitions.hex_0e.hex_0a.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreAState1
import Definitions.hex_39.hex_fa.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreAState2
import Definitions.hex_a3.hex_4e.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreAState3a
import Definitions.hex_e8.hex_ca.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreBData1
import Definitions.hex_c5.hex_fa.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreBData2
import Definitions.hex_71.hex_95.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreBArgData
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByCases
import Mathlib.Tactic.Ext

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
Block-0 CoreB decide/proof split. Prefix / block-0 helper only; not a full-word W1F certificate.
-/

open IntMul.Kappa.R8.Bit.Oppbank
open IntMul.Kappa.R8.Bit.Oppbank.Gen (genF genStepF mvF)
open IntMul.Kappa.R8.Bit.Oppbank.Lab (ValidOn MovesV)
open IntMul.Kappa.R8.Bit.Oppbank.Pnd (nestOK argRel isND)
open IntMul.Kappa.R8.Bit.Oppbank.QHNetRecR

/-!
Equality of gateArgLeft / gateArgRight with pack projections. Prefix / block-0 helper only; not a full-word W1F certificate.
-/

theorem gateArgLeft_eq :
    gatePack.map (fun g => (gateTp g, gateN g)) = gateArgLeft := by
  decide

theorem gateArgRight_eq :
    gatePack.map (fun g => (gateTb g, gateN g)) = gateArgRight := by
  decide


