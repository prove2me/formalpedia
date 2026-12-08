-- Prove2me | Definitions.hex_a6.hex_bb.Def_ArtinHolomorphy_Statement_v2
-- name    : ArtinHolomorphy_Statement_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:08.783093+00:00
-- url     : https://prove2.me/theorems/a6bbb321-476f-5fac-bc8c-cd14ba5b66dd
-- title:
--   Artin holomorphy (statement)
-- statement:
--   The proposition that the Artin conjecture on holomorphy of L-series holds.
-- source:
--   alpo.ge/statements_only, ArtinHolomorphy.lean:57

module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Definitions.hex_d1.hex_a9.Def_ArtinHolomorphy_ArtinLSeries_ArtinConjecture_v2

@[expose] public section
namespace ArtinHolomorphy

def Statement : Prop :=
  ArtinLSeries.ArtinConjecture


