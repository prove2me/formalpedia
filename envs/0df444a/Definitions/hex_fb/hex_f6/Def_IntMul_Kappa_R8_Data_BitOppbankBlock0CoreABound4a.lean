-- Prove2me | Definitions.hex_fb.hex_f6.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreABound4a
-- name    : IntMul_Kappa_R8_Data_BitOppbankBlock0CoreABound4a
-- status  : Definition
-- author  : @Ethan Cheung Wang
-- created : 2026-11-15T17:31:08.428122+00:00
-- url     : https://prove2.me/theorems/fbf6d8a7-158a-4fe3-9242-4140f026e2fa
-- title:
--   Abstract frozen right-associated prefix bounds
-- statement:
--   # Abstract frozen right-associated prefix bounds
--
--   An abstract lemma giving right-associated `MovesV` bounds for a word `W ++ (copyoND ++ leafMix)` under the hypothesis `W = preF`. Prefix / block-0 helper only; not a full-word W1F certificate.
--
--   ## Formalization Note
--
--   Lean definition name: `IntMul_Kappa_R8_Data_BitOppbankBlock0CoreABound4a`.
-- source:
--   IntMul Kappa R8 Bit Oppbank FormalOK: IntMul_Kappa_R8_Data_BitOppbankBlock0CoreABound4a split. Prefix / block-0 helper only; not a full-word W1F certificate.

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
import Definitions.hex_fc.hex_1a.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreABound1
import Definitions.hex_32.hex_2d.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreABound2
import Definitions.hex_c7.hex_6a.Def_IntMul_Kappa_R8_Data_BitOppbankBlock0CoreABound3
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
Abstract `MovesV_genF_append_bounds` specialized at `initR` but not at `preF`. Prefix / block-0 helper only; not a full-word W1F certificate.
-/

open IntMul.Kappa.R8.Bit.Oppbank
open IntMul.Kappa.R8.Bit.Oppbank.Gen (genF genStepF mvF)
open IntMul.Kappa.R8.Bit.Oppbank.Lab (ValidOn MovesV)
open IntMul.Kappa.R8.Bit.Oppbank.Pnd (nestOK argRel isND)
open IntMul.Kappa.R8.Bit.Oppbank.QHNetRecR

/-- Frozen in the prefix `W`. Applied at `W = preF` by `rfl` in the next pack. -/
theorem preF_copyoND_leafMix_bounds_right_of
    (W : List (ℕ × List ℕ × List (ℕ × ℕ)))
    (hW : W = preF)
    (h : MovesV (genF initR W).2 ∧
      ∀ x, (genF initR W).1 x < SupG.codeBound)
    (h' : MovesV (genF (genF initR W).1 (copyoND ++ leafMix)).2 ∧
      ∀ x, (genF (genF initR W).1 (copyoND ++ leafMix)).1 x < SupG.codeBound) :
    MovesV (genF initR (W ++ (copyoND ++ leafMix))).2 ∧
      ∀ x, (genF initR (W ++ (copyoND ++ leafMix))).1 x < SupG.codeBound := by
  exact MovesV_genF_append_bounds initR W (copyoND ++ leafMix) h h'


