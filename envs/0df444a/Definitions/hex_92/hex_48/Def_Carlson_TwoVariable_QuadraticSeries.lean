-- Prove2me | Definitions.hex_92.hex_48.Def_Carlson_TwoVariable_QuadraticSeries
-- name    : Carlson_TwoVariable_QuadraticSeries
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:25:52.751203+00:00
-- url     : https://prove2.me/theorems/92485d66-338f-4cd9-ad72-1f4ceac2e347
-- title:
--   Quadratic Series
-- statement:
--   Definitions and structural lemmas for Quadratic Series, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSeries.lean

module
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Bounds
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
def quadraticSeriesCoeff (a c : ℂ) (m k : ℕ) : ℂ :=
  (ascPochhammer ℂ (2 * m + k)).eval a /
    ((ascPochhammer ℂ m).eval c * (m.factorial : ℂ) * k.factorial) * (-1) ^ k
end DirichletTransform.TwoVariable
end


