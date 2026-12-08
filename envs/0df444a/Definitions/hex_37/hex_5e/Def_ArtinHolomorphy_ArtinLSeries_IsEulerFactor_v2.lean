-- Prove2me | Definitions.hex_37.hex_5e.Def_ArtinHolomorphy_ArtinLSeries_IsEulerFactor_v2
-- name    : ArtinHolomorphy_ArtinLSeries_IsEulerFactor_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:22.467296+00:00
-- url     : https://prove2.me/theorems/375e0c57-94fc-5bbd-bc04-b4d57b9ed35f
-- title:
--   Euler factor of an Artin representation
-- statement:
--   A predicate saying a polynomial $P$ equals $\det(1 - zA)$, where $A$ is a Frobenius element acting on the inertia invariants above the prime $v$.
-- source:
--   alpo.ge/statements_only, ArtinHolomorphy.lean:34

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
public import Definitions.hex_ce.hex_3b.Def_ArtinHolomorphy_ArtinLSeries_IsFrobeniusAt_v2
public import Definitions.hex_c0.hex_87.Def_ArtinHolomorphy_ArtinLSeries_inertiaInvariants_v2

@[expose] public section
namespace ArtinHolomorphy
namespace ArtinLSeries
noncomputable section
open NumberField IsDedekindDomain
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]

def IsEulerFactor (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K))
    (P : ℂ → ℂ) : Prop :=
  ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt v σ Q ∧
      ∃ A : Module.End ℂ (inertiaInvariants ρ Q),
        (∀ x : inertiaInvariants ρ Q, (A x : V) = ρ σ x) ∧
        ∀ z : ℂ, P z = LinearMap.det (1 - z • A)


