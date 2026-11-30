-- Prove2me | solution 1 for PaleyWeil.abs_splitCharacterSum_le
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:59:42.251531+00:00
-- url     : https://prove2.me/submissions/ac329963-8761-485b-966e-eacd4a963e65

import Theorems.hex_ec.hex_81.Thm_PaleyWeil_splitLPrimeSum_eq_extension_sum
import Theorems.hex_96.hex_b2.Thm_PaleyWeil_splitLCoeff_newton
import Theorems.hex_38.hex_78.Thm_PaleyWeil_splitLPolynomial_logDerivative_of_recurrence
import Theorems.hex_28.hex_31.Thm_PaleyWeil_norm_first_logDerivative_le_degree_mul
import Theorems.hex_11.hex_97.Thm_WeilStepanov_weil_stepanov
import Definitions.hex_2b.hex_f1.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_SplitLPolynomial
import Mathlib
import Definitions.hex_7c.hex_76.Def_Sensitivity214439_Phase0_RiemannHypothesisCurves_SplitEvenReduction
import Mathlib.Algebra.BigOperators.Fin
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
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Choose.Sum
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
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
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


/-!
Sharp Weil bounds for products of distinct linear factors. The proof combines
the exact unique-factorization recurrence with the verified weak Stepanov
estimate in every finite extension and complex power-sum amplification.
-/
open Polynomial Finset
open scoped PowerSeries
open PaleyWeil
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]


open Polynomial in
lemma ext_sum_bound {L : Type*} [Field L] [Fintype L] [DecidableEq L] (hL : ringChar L ≠ 2)
    (t : Finset L) (ht : 1 ≤ t.card) (hq : t.card < Fintype.card L) :
    |((∑ x : L, quadraticChar L (∏ a ∈ t, (x - a)) : ℤ) : ℝ)| ≤
      16 * (t.card : ℝ)^2 * Real.sqrt (Fintype.card L) := by
  set m := t.card with hm
  have hsq1 : (1:ℝ) ≤ Real.sqrt (Fintype.card L) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Fintype.card_pos
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast ht
  by_cases hbig : 16 * m ^ 2 ≤ Fintype.card L
  · obtain ⟨c, hc⟩ : ∃ c : L, c ∉ t := by
      by_contra h
      push Not at h
      have : t = Finset.univ := Finset.eq_univ_iff_forall.2 h
      rw [this, Finset.card_univ] at hm; omega
    set f : L[X] := ∏ a ∈ t, (X - C (a - c)) with hf
    have hdeg : f.natDegree = m := by
      rw [hf, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
    have heval : ∀ x, f.eval x = ∏ a ∈ t, ((x + c) - a) := by
      intro x
      rw [hf, Polynomial.eval_prod]
      refine Finset.prod_congr rfl (fun a _ => ?_)
      simp; ring
    have hshift : ∑ x : L, quadraticChar L (∏ a ∈ t, (x - a)) = ∑ x : L, quadraticChar L (f.eval x) := by
      simp only [heval]
      exact (Equiv.sum_comp (Equiv.addRight c) (fun y => quadraticChar L (∏ a ∈ t, (y - a)))).symm
    have hsep : f.Separable := by
      rw [hf]
      apply Polynomial.separable_prod_X_sub_C_iff'.2
      intro x _ y _ h
      exact sub_left_injective h
    have h0 : f.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, heval, Finset.prod_ne_zero_iff]
      intro a ha
      rw [zero_add, sub_ne_zero]
      rintro rfl; exact hc ha
    have hns : ¬ ∃ g : (AlgebraicClosure L)[X], f.map (algebraMap L (AlgebraicClosure L)) = g ^ 2 := by
      rintro ⟨g, hg⟩
      have h1 : (g^2).Separable := hg ▸ hsep.map
      have h2 : IsUnit g := h1.squarefree g (by rw [sq])
      have h3 : (g^2).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (h2.pow 2)
      rw [← hg, Polynomial.natDegree_map, hdeg] at h3
      omega
    have hodd : Odd (Fintype.card L) := by
      rw [Nat.odd_iff]
      exact FiniteField.odd_card_of_char_ne_two hL
    have W := WeilStepanov.weil_stepanov f hodd (by omega) h0 hns (by rw [hdeg]; exact hbig)
    have hcount : (Nat.card {p : L × L // p.2 ^ 2 = f.eval p.1} : ℤ)
        = Fintype.card L + ∑ x : L, quadraticChar L (f.eval x) := by
      rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun x y : L => y^2 = f.eval x)),
        Nat.card_sigma]
      have : ∀ x : L, (Nat.card {y : L // y^2 = f.eval x} : ℤ) = quadraticChar L (f.eval x) + 1 := by
        intro x
        rw [← quadraticChar_card_sqrts hL (f.eval x), Nat.card_eq_fintype_card, Set.toFinset_card]
        rfl
      push_cast
      rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_add_distrib]
      simp [add_comm]
    rw [hcount, add_sub_cancel_left, hdeg] at W
    rw [hshift]
    have hns' : ((Nat.sqrt (Fintype.card L) : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card L) := Real.nat_sqrt_le_real_sqrt
    have WR : |((∑ x : L, quadraticChar L (f.eval x) : ℤ) : ℝ)| ≤ 8 * (m:ℝ) * ((Nat.sqrt (Fintype.card L) : ℝ) + 1) := by
      exact_mod_cast W
    refine WR.trans ?_
    have : 8 * (m:ℝ) * ((Nat.sqrt (Fintype.card L) : ℝ) + 1) ≤ 8 * (m:ℝ) * (2 * Real.sqrt (Fintype.card L)) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine this.trans ?_
    have : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith
    nlinarith [Real.sqrt_nonneg (Fintype.card L : ℝ)]
  · have htriv : |((∑ x : L, quadraticChar L (∏ a ∈ t, (x - a)) : ℤ) : ℝ)| ≤ (Fintype.card L : ℝ) := by
      have : |∑ x : L, quadraticChar L (∏ a ∈ t, (x - a))| ≤ (Fintype.card L : ℤ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ y : L, |quadraticChar L y| ≤ 1 := by
          intro y
          by_cases hy : y = 0
          · simp [hy]
          · rcases quadraticChar_dichotomy hy with h | h <;> simp [h]
        refine (Finset.sum_le_sum (fun x _ => this _)).trans ?_
        simp
      exact_mod_cast this
    refine htriv.trans ?_
    have h2 : (Fintype.card L : ℝ) ≤ 16 * (m:ℝ)^2 := by
      have : Fintype.card L ≤ 16 * m^2 := by omega
      exact_mod_cast this
    refine h2.trans ?_
    nlinarith [sq_nonneg (m:ℝ)]

theorem _root_.solution (hK : ringChar K ≠ 2) (s : Finset K)
    (hs3 : 3 ≤ s.card) (hq : 6 * s.card < Fintype.card K) :
    |(splitCharacterSum s : ℝ)| ≤
      ((s.card - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card K)  := by
  classical
  have hs : s.Nonempty := Finset.card_pos.1 (by omega)
  have hD := PaleyWeil.splitLPolynomial_logDerivative_of_recurrence hK s hs (PaleyWeil.splitLCoeff_newton s)
  have h0 : (PaleyWeil.splitLPolynomial s).coeff 0 = 1 := by
    unfold PaleyWeil.splitLPolynomial
    rw [Polynomial.ofFn_coeff_eq_val_of_lt _ (by omega : 0 < s.card)]
    have : PaleyWeil.splitLCoeff s 0 = 1 := by
      unfold PaleyWeil.splitLCoeff
      have h1 : IsMonicOfDegree (1 : Polynomial K) 0 := by simp
      rw [tsum_eq_single (⟨1, h1⟩ : {P : Polynomial K // IsMonicOfDegree P 0})]
      · simp [PaleyWeil.splitQuadraticWeight]
      · rintro ⟨P, hP⟩ hne
        exact absurd (Subtype.ext (Polynomial.isMonicOfDegree_zero_iff.1 hP)) hne
    simp [this]
  have hdeg : (PaleyWeil.splitLPolynomial s).natDegree < s.card := by
    unfold PaleyWeil.splitLPolynomial
    exact Polynomial.ofFn_natDegree_lt (by omega) _
  set q : ℝ := (Fintype.card K : ℝ) with hqdef
  have hqpos : 0 < Real.sqrt q := by
    apply Real.sqrt_pos.2
    rw [hqdef]; exact_mod_cast Fintype.card_pos
  obtain ⟨p, hp⟩ := CharP.exists K
  have hpf : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have hchar : ringChar K = p := ringChar.eq K p
  have hbound : ∀ n : ℕ, 0 < n → ‖(PaleyWeil.splitLPrimeSum s n : ℂ)‖
      ≤ (16 * (s.card:ℝ)^2) * (Real.sqrt q) ^ n := by
    intro n hn
    have : NeZero n := ⟨by omega⟩
    letI : Algebra (ZMod p) K := ZMod.algebra K p
    let L := FiniteField.Extension K p n
    letI : Fintype L := Fintype.ofFinite L
    letI : DecidableEq L := Classical.decEq L
    have hLchar : ringChar L ≠ 2 := by
      rw [← Algebra.ringChar_eq K L]; exact hK
    have hrank : Module.finrank K L = n := FiniteField.finrank_extension K p n
    have hcard : Fintype.card L = Fintype.card K ^ n := by
      rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
    have heq := PaleyWeil.splitLPrimeSum_eq_extension_sum (L := L) hK hLchar s
    rw [hrank] at heq
    set t : Finset L := s.image (algebraMap K L) with ht
    have htc : t.card = s.card :=
      Finset.card_image_of_injective _ (algebraMap K L).injective
    have hsum : ∑ x : L, quadraticChar L (∏ a ∈ s, (x - algebraMap K L a))
        = ∑ x : L, quadraticChar L (∏ a ∈ t, (x - a)) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [ht, Finset.prod_image (fun a _ b _ h => (algebraMap K L).injective h)]
    have hlt : t.card < Fintype.card L := by
      rw [htc, hcard]
      have : Fintype.card K ≤ Fintype.card K ^ n := Nat.le_self_pow (by omega) _
      omega
    have B := ext_sum_bound hLchar t (by omega) hlt
    rw [← hsum, ← heq, htc] at B
    have hsqrt : Real.sqrt (Fintype.card L : ℝ) = (Real.sqrt q) ^ n := by
      rw [hcard, hqdef]; push_cast
      rw [eq_comm, ← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) n), ← pow_mul, mul_comm, pow_mul,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hsqrt] at B
    simpa using B
  have main := PaleyWeil.norm_first_logDerivative_le_degree_mul (PaleyWeil.splitLPolynomial s) h0
    (fun n => (PaleyWeil.splitLPrimeSum s n : ℂ)) hD hqpos hbound
  have hB1 : PaleyWeil.splitLPrimeSum s 1 = PaleyWeil.splitCharacterSum s := by
    have heq := PaleyWeil.splitLPrimeSum_eq_extension_sum (K := K) (L := K) hK hK s
    rw [Module.finrank_self] at heq
    rw [heq]; rfl
  rw [hB1] at main
  have : ‖(PaleyWeil.splitCharacterSum s : ℂ)‖ = |(PaleyWeil.splitCharacterSum s : ℝ)| := by
    simp
  rw [this] at main
  refine main.trans (mul_le_mul_of_nonneg_right ?_ hqpos.le)
  exact_mod_cast (by omega : (PaleyWeil.splitLPolynomial s).natDegree ≤ s.card - 1)


