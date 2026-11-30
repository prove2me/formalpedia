-- Prove2me | Definitions.hex_85.hex_40.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreBDecPackBounds
-- name    : IntMul_Kappa_R8_Data_BitOppbankBlock0CoreBDecPackBounds
-- status  : Definition
-- author  : @Ethan Cheung Wang
-- created : 2026-11-15T17:33:22.368194+00:00
-- url     : https://prove2.me/theorems/8540c1ee-e73a-48f5-931c-f40d91908351
-- title:
--   Block-0 gate-pack simple bounds
-- statement:
--   # Block-0 gate-pack simple bounds
--
--   Uniform numeric bounds on pivot, base, freshness, and type indices of every block-0 gate. Prefix / block-0 helper only; not a full-word W1F certificate.
--
--   ## Formalization Note
--
--   Lean definition name: `IntMul_Kappa_R8_Data_BitOppbankBlock0CoreBDecPackBounds`.
-- source:
--   IntMul Kappa R8 Bit Oppbank FormalOK: IntMul_Kappa_R8_Data_BitOppbankBlock0CoreBDecPackBounds split. Prefix / block-0 helper only; not a full-word W1F certificate.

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

theorem gatePack_simple_bounds :
    ∀ g ∈ gatePack,
      gatePiv g < 11099 ∧
      1 ≤ gateBp g ∧ gateBp g - 1 < 11099 ∧
      gateNf g ≤ 5 ∧
      gateTp g < 1771 ∧ gateTb g < 1771 ∧
      gateN g ≤ 20278 := by
  decide


