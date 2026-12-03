-- Prove2me | Definitions.hex_11.hex_44.Def_HodgeComputerFPT_GysinBindCupAPI
-- name    : HodgeComputerFPT_GysinBindCupAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:03:36.264676+00:00
-- url     : https://prove2.me/theorems/1144577c-240f-588b-91ee-f687503db42d
-- title:
--   HodgeComputer definitions: GysinBindCupAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindCupAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindCup.lean

import Definitions.hex_0a.hex_09.Def_HodgeComputerFPT_GysinBindChartAPI
import Definitions.hex_9c.hex_3f.Def_HodgeComputerFPT_CechOmegaLiftAPI
import Theorems.hex_b5.hex_fe.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindCup_main

set_option autoImplicit false

noncomputable section

namespace FptGysinBindCup

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptGysinClass FptGysinBindChart
open FptCechOmegaLift hiding wt5 wt5_le_two

theorem gysinClassM'_cup_omegaR_eq_bridge6Cocycle :
    H_dR_cup sU1xTK ⟨cov24⟩ 4 3
        (H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov24⟩ ⟨covWM'⟩ 4 gysinClassM')
        (H_dR_pullback prodDataU1xTK.h₂ ⟨cov24⟩ hTK_cov 3 omegaR_TK) =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov24 7
        ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_main

end FptGysinBindCup


