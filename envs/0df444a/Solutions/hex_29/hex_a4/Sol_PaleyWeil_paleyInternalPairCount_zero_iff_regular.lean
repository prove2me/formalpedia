-- Prove2me | solution 1 for PaleyWeil.paleyInternalPairCount_zero_iff_regular
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:33:26.757265+00:00
-- url     : https://prove2.me/submissions/ecb6defe-b7a0-4304-81d8-05bbbf8b28d7

import Theorems.hex_65.hex_af.Thm_PaleyWeil_sum_paleyInternalIncidence
import Mathlib
import Definitions.hex_f3.hex_e1.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_Paley2659LowMoments
import Definitions.hex_6d.hex_61.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_Paley2659TripleHull
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

namespace Finset
end Finset
namespace PaleyWeil
end PaleyWeil
namespace Polynomial
end Polynomial


/-! Analytic, score-conditioned population hulls for three Paley vertices.

No enumeration of field elements or triples is used. The two possible internal
score types give a one-dimensional affine family, whose endpoints follow from
the proved cubic character estimate. Four-vertex orbit hulls are unnecessary for
the retained campaign certificate.
-/
open Finset Polynomial
open PaleyWeil
open scoped Classical


theorem _root_.solution (H : Finset PaleyField)
    (hH : H.card = 3) :
    paleyInternalPairCount H = 0 ↔ ∀ x ∈ H, paleyPositiveCount H x = 1  := by
  classical
  have hs : (∑ x ∈ H, (PaleyWeil.paleyPositiveCount H x : ℤ)) = 3 := by
    rw [PaleyWeil.sum_paleyInternalIncidence H, hH]; rfl
  have hs' : ∑ x ∈ H, PaleyWeil.paleyPositiveCount H x = 3 := by exact_mod_cast hs
  unfold PaleyWeil.paleyInternalPairCount
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h x hx
    have le1 : ∀ y ∈ H, PaleyWeil.paleyPositiveCount H y ≤ 1 := by
      intro y hy
      have := Nat.choose_eq_zero_iff.1 (h y hy)
      omega
    by_contra hne
    have : ∑ y ∈ H, PaleyWeil.paleyPositiveCount H y < ∑ y ∈ H, 1 :=
      Finset.sum_lt_sum le1 ⟨x, hx, by have := le1 x hx; omega⟩
    simp [hs', hH] at this
  · intro h x hx
    rw [h x hx]; rfl


