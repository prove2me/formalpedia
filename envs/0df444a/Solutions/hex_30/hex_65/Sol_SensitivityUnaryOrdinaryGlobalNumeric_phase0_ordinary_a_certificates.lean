-- Prove2me | solution 1 for SensitivityUnaryOrdinaryGlobalNumeric.phase0_ordinary_a_certificates
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:32:48.941889+00:00
-- url     : https://prove2.me/submissions/81328564-9ae7-4dac-8b93-f0a008f90e5b

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Definitions.hex_e5.hex_91.Def_Sensitivity214439_Phase0_Solutions_UnaryOrdinaryGlobalData
import Definitions.hex_48.hex_28.Def_Sensitivity214439_Phase0_Solutions_UnaryOrdinaryGlobalNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FinCases

namespace SensitivityUnaryOrdinaryGlobalNumeric
end SensitivityUnaryOrdinaryGlobalNumeric


open SensitivityUnaryOrdinaryGlobalNumeric


set_option maxRecDepth 100000 in
theorem c00 : check (SensitivityUnaryGainNumeric.phase0.allowance 0) (decide ((0:Fin 12) = 0)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 0 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c01 : check (SensitivityUnaryGainNumeric.phase0.allowance 1) (decide ((0:Fin 12) = 1)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 0 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c11 : check (SensitivityUnaryGainNumeric.phase0.allowance 1) (decide ((1:Fin 12) = 1)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 1 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c02 : check (SensitivityUnaryGainNumeric.phase0.allowance 2) (decide ((0:Fin 12) = 2)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 0 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c12 : check (SensitivityUnaryGainNumeric.phase0.allowance 2) (decide ((1:Fin 12) = 2)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 1 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c22 : check (SensitivityUnaryGainNumeric.phase0.allowance 2) (decide ((2:Fin 12) = 2)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 2 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c03 : check (SensitivityUnaryGainNumeric.phase0.allowance 3) (decide ((0:Fin 12) = 3)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 0 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c13 : check (SensitivityUnaryGainNumeric.phase0.allowance 3) (decide ((1:Fin 12) = 3)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 1 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c23 : check (SensitivityUnaryGainNumeric.phase0.allowance 3) (decide ((2:Fin 12) = 3)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 2 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c33 : check (SensitivityUnaryGainNumeric.phase0.allowance 3) (decide ((3:Fin 12) = 3)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 3 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c04 : check (SensitivityUnaryGainNumeric.phase0.allowance 4) (decide ((0:Fin 12) = 4)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 0 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c14 : check (SensitivityUnaryGainNumeric.phase0.allowance 4) (decide ((1:Fin 12) = 4)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 1 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c24 : check (SensitivityUnaryGainNumeric.phase0.allowance 4) (decide ((2:Fin 12) = 4)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 2 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c34 : check (SensitivityUnaryGainNumeric.phase0.allowance 4) (decide ((3:Fin 12) = 4)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 3 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c44 : check (SensitivityUnaryGainNumeric.phase0.allowance 4) (decide ((4:Fin 12) = 4)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 4 4) = true := by
  decide +kernel

theorem _root_.solution (i j : Fin 12) (hij : i ≤ j) (hj : j.val < 5) :
    check (SensitivityUnaryGainNumeric.phase0.allowance j) (decide (i = j)) phase0Prices
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 0 i.val j.val) = true  := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj'⟩ := j
  change j < 5 at hj
  change i ≤ j at hij
  match i, j, hi, hj', hij, hj with
  | 0, 0, _, _, _, _ => exact c00
  | 0, 1, _, _, _, _ => exact c01
  | 1, 1, _, _, _, _ => exact c11
  | 0, 2, _, _, _, _ => exact c02
  | 1, 2, _, _, _, _ => exact c12
  | 2, 2, _, _, _, _ => exact c22
  | 0, 3, _, _, _, _ => exact c03
  | 1, 3, _, _, _, _ => exact c13
  | 2, 3, _, _, _, _ => exact c23
  | 3, 3, _, _, _, _ => exact c33
  | 0, 4, _, _, _, _ => exact c04
  | 1, 4, _, _, _, _ => exact c14
  | 2, 4, _, _, _, _ => exact c24
  | 3, 4, _, _, _, _ => exact c34
  | 4, 4, _, _, _, _ => exact c44
  | 1, 0, _, _, h, _ => exact absurd h (by omega)
  | 2, 0, _, _, h, _ => exact absurd h (by omega)
  | 2, 1, _, _, h, _ => exact absurd h (by omega)
  | 3, 0, _, _, h, _ => exact absurd h (by omega)
  | 3, 1, _, _, h, _ => exact absurd h (by omega)
  | 3, 2, _, _, h, _ => exact absurd h (by omega)
  | 4, 0, _, _, h, _ => exact absurd h (by omega)
  | 4, 1, _, _, h, _ => exact absurd h (by omega)
  | 4, 2, _, _, h, _ => exact absurd h (by omega)
  | 4, 3, _, _, h, _ => exact absurd h (by omega)
  | i+5, j, _, _, h, h2 => exact absurd h (by omega)
  | i, j+5, _, _, h, h2 => exact absurd h2 (by omega)


