-- Prove2me | Definitions.hex_c0.hex_87.Def_ArtinHolomorphy_ArtinLSeries_inertiaInvariants_v2
-- name    : ArtinHolomorphy_ArtinLSeries_inertiaInvariants_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:26.483873+00:00
-- url     : https://prove2.me/theorems/c0878b93-e718-5c73-83be-bd7caf222817
-- title:
--   Inertia invariants of a representation
-- statement:
--   For a representation of the Galois group of $L/K$ and a prime ideal $Q$ of $L$, the subspace fixed by the inertia group at $Q$.
-- source:
--   alpo.ge/statements_only, ArtinHolomorphy.lean:27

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

@[expose] public section
namespace ArtinHolomorphy
namespace ArtinLSeries
noncomputable section
open NumberField IsDedekindDomain
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]

def inertiaInvariants (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L)) :
    Submodule ℂ V :=
  Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[K] L)).subtype)


