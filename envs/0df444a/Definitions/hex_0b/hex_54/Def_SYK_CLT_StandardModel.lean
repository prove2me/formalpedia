-- Prove2me | Definitions.hex_0b.hex_54.Def_SYK_CLT_StandardModel
-- name    : SYK_CLT_StandardModel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:37:11.387544+00:00
-- url     : https://prove2.me/theorems/0b54e3ac-6921-5cf3-adc7-795af9dd55a8
-- title:
--   Standard Model
-- statement:
--   Definitions and structural lemmas for Standard Model, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/StandardModel.lean

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_5a.hex_b4.Def_SYK_Model_StandardRepresentation
public import Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
public import Definitions.hex_d7.hex_2f.Def_SYK_CLT_Normalization
public import Mathlib.Analysis.Matrix.Normed
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
namespace SYK.CLT
@[expose] def standardSetting (q : ℕ) (hq : Even q) (hq4 : 4 ≤ q) : Setting q where
  q_even := hq
  q_ge_four := hq4
  N n := q + 2 * n
  N_even n := hq.add ⟨n, by omega⟩
  q_le_N n := Nat.le_add_right q (2 * n)
  N_tendsto := tendsto_atTop.2 fun b =>
    eventually_atTop.2 ⟨b, fun n hn => by omega⟩
  d n := StandardBasis ((q + 2 * n) / 2)
  fintype n := inferInstance
  decidableEq n := inferInstance
  nonempty n := inferInstance
  majorana n := standardMajoranaSystem (q + 2 * n) (hq.add ⟨n, by omega⟩)
end SYK.CLT


