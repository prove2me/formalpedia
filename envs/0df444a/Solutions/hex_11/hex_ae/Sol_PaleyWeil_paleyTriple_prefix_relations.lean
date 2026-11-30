-- Prove2me | solution 1 for PaleyWeil.paleyTriple_prefix_relations
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:33:54.291674+00:00
-- url     : https://prove2.me/submissions/bd36a71d-b6a6-4aa7-a204-f5aaee0d93f1

import Theorems.hex_53.hex_e6.Thm_PaleyWeil_paleyCommonCount_card_two
import Theorems.hex_65.hex_af.Thm_PaleyWeil_sum_paleyInternalIncidence
import Mathlib
import Definitions.hex_f3.hex_e1.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_Paley2659LowMoments
import Definitions.hex_a6.hex_c4.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_Paley2659PopulationMajorant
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


set_option maxRecDepth 100000 in
theorem _root_.solution (H : Finset PaleyField) (hH : H.card = 3) :
    (paleyPrefixCount H 1 : ℤ) =
        1992 - (paleyInternalPairCount H : ℤ) - 2 * (paleyPrefixCount H 0 : ℤ) ∧
      (paleyPrefixCount H 2 : ℤ) =
        1992 + (paleyInternalPairCount H : ℤ) + (paleyPrefixCount H 0 : ℤ)  := by
  classical
  have hq : Fintype.card PaleyWeil.PaleyField = 2659 := ZMod.card 2659
  have hchar : ringChar PaleyWeil.PaleyField ≠ 2 := by
    rw [show ringChar PaleyWeil.PaleyField = 2659 from ZMod.ringChar_zmod_n 2659]; norm_num
  have hone : ∀ A : Finset PaleyWeil.PaleyField, A.card = 1 → PaleyWeil.paleyCommonCount A = 1329 := by
    intro A hA
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA
    unfold PaleyWeil.paleyCommonCount
    simp only [Finset.mem_singleton, forall_eq]
    unfold PaleyWeil.paleySign
    have h0 : ∑ x : PaleyWeil.PaleyField, quadraticChar PaleyWeil.PaleyField (x - a) = 0 := by
      rw [← quadraticChar_sum_zero hchar]
      exact Equiv.sum_comp (Equiv.subRight a) (fun y => quadraticChar PaleyWeil.PaleyField y)
    have hpt : ∀ x : PaleyWeil.PaleyField, (2:ℤ) * (if quadraticChar PaleyWeil.PaleyField (x - a) = 1 then 1 else 0)
        = 1 + quadraticChar PaleyWeil.PaleyField (x - a) - (if x = a then 1 else 0) := by
      intro x
      by_cases hx : x = a
      · simp [hx]
      · rcases quadraticChar_dichotomy (sub_ne_zero.2 hx) with h | h <;> simp [h, hx]
    have := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hpt x)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, h0, Finset.sum_boole] at this
    simp only [Finset.sum_const, Finset.card_univ, hq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [show (2659 • (1:ℤ)) + 0 - 1 = 2658 by norm_num] at this
    exact_mod_cast (by omega : ((Finset.univ.filter (fun x : PaleyWeil.PaleyField => quadraticChar PaleyWeil.PaleyField (x - a) = 1)).card : ℤ) = 1329)
  have hcommon : ∀ j : ℕ, (∑ x : PaleyWeil.PaleyField, (Nat.choose (PaleyWeil.paleyPositiveCount H x) j : ℤ))
      = ∑ A ∈ H.powersetCard j, (PaleyWeil.paleyCommonCount A : ℤ) := by
    intro j
    have hx : ∀ x : PaleyWeil.PaleyField, (Nat.choose (PaleyWeil.paleyPositiveCount H x) j : ℤ)
        = ∑ A ∈ H.powersetCard j, (if (∀ a ∈ A, PaleyWeil.paleySign a x = 1) then (1:ℤ) else 0) := by
      intro x
      unfold PaleyWeil.paleyPositiveCount
      rw [← Finset.card_powersetCard, Finset.sum_boole]
      congr 2
      ext A
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun a ha => (h1 ha).1, h2⟩, fun a ha => (h1 ha).2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨fun a ha => ⟨h1 ha, h3 a ha⟩, h2⟩
    simp only [hx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [Finset.sum_boole]
    rfl
  have hN : ∀ f : ℕ, f ≤ 2 → PaleyWeil.paleyPrefixCount H f
      = ((Finset.univ \ H).filter (fun x => 3 - f ≤ PaleyWeil.paleyPositiveCount H x)).card := by
    intro f _
    unfold PaleyWeil.paleyPrefixCount
    congr 1; ext x; simp [hH]
  have hle : ∀ x, PaleyWeil.paleyPositiveCount H x ≤ 3 := by
    intro x; unfold PaleyWeil.paleyPositiveCount; rw [← hH]; exact Finset.card_filter_le _ _
  have split : ∀ g : PaleyWeil.PaleyField → ℤ, ∑ x ∈ Finset.univ \ H, g x = (∑ x, g x) - ∑ x ∈ H, g x := by
    intro g; rw [← Finset.sum_sdiff (Finset.subset_univ H) (f := g)]; ring
  have m1 : ∑ x ∈ Finset.univ \ H, (Nat.choose (PaleyWeil.paleyPositiveCount H x) 1 : ℤ) = 3984 := by
    rw [split, hcommon 1]
    have a : ∑ A ∈ H.powersetCard 1, (PaleyWeil.paleyCommonCount A : ℤ) = 3987 := by
      rw [Finset.sum_congr rfl (fun A hA => by rw [hone A (Finset.mem_powersetCard.1 hA).2])]
      simp [hH]
    have b : ∑ x ∈ H, (Nat.choose (PaleyWeil.paleyPositiveCount H x) 1 : ℤ) = 3 := by
      simp only [Nat.choose_one_right]
      rw [PaleyWeil.sum_paleyInternalIncidence H, hH]; rfl
    rw [a, b]; norm_num
  have m2 : ∑ x ∈ Finset.univ \ H, (Nat.choose (PaleyWeil.paleyPositiveCount H x) 2 : ℤ)
      = 1992 - (PaleyWeil.paleyInternalPairCount H : ℤ) := by
    rw [split, hcommon 2]
    have a : ∑ A ∈ H.powersetCard 2, (PaleyWeil.paleyCommonCount A : ℤ) = 1992 := by
      rw [Finset.sum_congr rfl (fun A hA => by rw [PaleyWeil.paleyCommonCount_card_two A (Finset.mem_powersetCard.1 hA).2])]
      simp [hH, Nat.choose]
    rw [a]
    unfold PaleyWeil.paleyInternalPairCount
    push_cast; ring
  have m0 : ∑ x ∈ Finset.univ \ H, (1:ℤ) = 2656 := by
    rw [split]; simp [hq, hH]
  have key : ∀ (T : Finset PaleyWeil.PaleyField),
      ((T.filter (fun x => 3 - 1 ≤ PaleyWeil.paleyPositiveCount H x)).card : ℤ)
        = (∑ x ∈ T, (Nat.choose (PaleyWeil.paleyPositiveCount H x) 2 : ℤ))
          - 2 * ((T.filter (fun x => 3 - 0 ≤ PaleyWeil.paleyPositiveCount H x)).card : ℤ) ∧
      ((T.filter (fun x => 3 - 2 ≤ PaleyWeil.paleyPositiveCount H x)).card : ℤ)
        = (∑ x ∈ T, (Nat.choose (PaleyWeil.paleyPositiveCount H x) 1 : ℤ))
          - (∑ x ∈ T, (Nat.choose (PaleyWeil.paleyPositiveCount H x) 2 : ℤ))
          + ((T.filter (fun x => 3 - 0 ≤ PaleyWeil.paleyPositiveCount H x)).card : ℤ) := by
    intro T
    simp only [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    constructor
    all_goals
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have := hle x
      generalize PaleyWeil.paleyPositiveCount H x = k at this ⊢
      interval_cases k <;> decide
  obtain ⟨k1, k2⟩ := key (Finset.univ \ H)
  rw [hN 0 (by omega), hN 1 (by omega), hN 2 (by omega)]
  rw [m2] at k1 k2
  rw [m1] at k2
  constructor
  · exact k1
  · rw [k2]; ring


