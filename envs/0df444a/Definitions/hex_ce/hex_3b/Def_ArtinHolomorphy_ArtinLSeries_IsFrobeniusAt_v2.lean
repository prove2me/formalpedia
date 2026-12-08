-- Prove2me | Definitions.hex_ce.hex_3b.Def_ArtinHolomorphy_ArtinLSeries_IsFrobeniusAt_v2
-- name    : ArtinHolomorphy_ArtinLSeries_IsFrobeniusAt_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:31.443954+00:00
-- url     : https://prove2.me/theorems/ce3b32d0-48cb-56d9-b02f-54ec5752f6ce
-- title:
--   Frobenius element condition at a prime
-- statement:
--   A predicate that holds when $\sigma$ acts on the ring of integers like the $q$-th power map modulo $Q$, where $q$ is the residue field size of $v$.
-- source:
--   alpo.ge/statements_only, ArtinHolomorphy.lean:31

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

def IsFrobeniusAt (v : HeightOneSpectrum (𝓞 K)) (σ : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q


