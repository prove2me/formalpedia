-- Prove2me | Definitions.hex_d1.hex_00.Def_Sublemma_Rem_mo_324503
-- name    : Sublemma_Rem_mo_324503
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:04.042818+00:00
-- url     : https://prove2.me/theorems/d1009026-c3f2-59a3-b648-5109c2773625
-- title:
--   Helpers for mo:324503
-- statement:
--   Lean definitions for SPP_n = TSPP_n * TSSCPP_{2n} for plane partition product formulas.
--
--   Source: https://mathoverflow.net/questions/324503
-- source:
--   https://mathoverflow.net/questions/324503

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `SPP_n = prod_{i,j=1}^n (i+j+n-1)/(i+j+j-2)`. -/
def SPP (n : ℕ) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc 1 n,
    (((i : ℚ) + j + n - 1) / ((i : ℚ) + j + j - 2))

/-- `TSPP_n = prod_{1<=i<=j<=n} (i+j+n-1)/(i+j+j-2)`. -/
def TSPP (n : ℕ) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc i n,
    (((i : ℚ) + j + n - 1) / ((i : ℚ) + j + j - 2))

/-- `TSSCPP_{2n} = prod_{1<=i<=j<=n} (i+j+n-1)/(i+j+i-1)`. -/
def TSSCPP2 (n : ℕ) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc i n,
    (((i : ℚ) + j + n - 1) / ((i : ℚ) + j + i - 1))

end Problem


