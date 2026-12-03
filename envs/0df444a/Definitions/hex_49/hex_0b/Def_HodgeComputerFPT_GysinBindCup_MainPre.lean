-- Prove2me | Definitions.hex_49.hex_0b.Def_HodgeComputerFPT_GysinBindCup_MainPre
-- name    : HodgeComputerFPT_GysinBindCup_MainPre
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:54:43.358137+00:00
-- url     : https://prove2.me/theorems/490bb861-14d1-5b33-aa5c-306f93be7f89
-- title:
--   HodgeComputer definitions: GysinBindCup MainPre
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindCup_MainPre` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindCup.lean

import Definitions.hex_14.hex_db.Def_HodgeComputerFPT_GysinBindCup_Cov80

set_option autoImplicit false

noncomputable section

namespace FptGysinBindCup

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptGysinClass FptGysinBindChart
open FptCechOmegaLift hiding wt5 wt5_le_two

structure GysinBindCupMainGysinBundle : Prop where
  gysin80_closed : (cechDeRhamBicomplex sU1xTK cov80).totD 4 gysin80 = 0
  gysinClassM'_eq_gysin80 :
    H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov24⟩ ⟨covWM'⟩ 4 gysinClassM' =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov80 4
        ((cechDeRhamComplex sU1xTK cov80).mkH 4 gysin80 gysin80_closed)

structure GysinBindCupMainOmegaBundle : Prop where
  omega80_closed : (cechDeRhamBicomplex sU1xTK cov80).totD 3 omega80 = 0
  pullback_omegaR_eq_omega80 :
    H_dR_pullback prodDataU1xTK.h₂ ⟨cov24⟩ hTK_cov 3 omegaR_TK =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov80 3
        ((cechDeRhamComplex sU1xTK cov80).mkH 3 omega80 omega80_closed)

end FptGysinBindCup


