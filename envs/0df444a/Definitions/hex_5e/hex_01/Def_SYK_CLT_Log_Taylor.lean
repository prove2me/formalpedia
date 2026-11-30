-- Prove2me | Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
-- name    : SYK_CLT_Log_Taylor
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:02:33.941998+00:00
-- url     : https://prove2.me/theorems/5e01641f-3230-5e4b-9ace-a4b3d8260ae2
-- title:
--   Taylor
-- statement:
--   Definitions and structural lemmas for Taylor, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Taylor.lean

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Algebra.Order.Star.Real
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace SYK.CLT
@[expose] noncomputable def Setting.logLinearError {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q) : ℝ :=
  S.Y β n g - 1 - Real.log (S.Y β n g)
end SYK.CLT


