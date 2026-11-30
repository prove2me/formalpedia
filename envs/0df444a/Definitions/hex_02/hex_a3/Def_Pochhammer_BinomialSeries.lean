-- Prove2me | Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
-- name    : Pochhammer_BinomialSeries
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:04:17.078664+00:00
-- url     : https://prove2.me/theorems/02a3ccfe-e7e8-4b11-8d54-17199869eeb9
-- title:
--   Binomial Series
-- statement:
--   Definitions and structural lemmas for Binomial Series, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BinomialSeries.lean

module
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
set_option autoImplicit true
@[expose] public section
open scoped Topology
public section
@[expose] section
noncomputable section
namespace Complex
end Complex
end


