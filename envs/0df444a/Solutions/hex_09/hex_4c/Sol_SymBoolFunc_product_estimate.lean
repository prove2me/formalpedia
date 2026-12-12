-- Prove2me | solution 1 for SymBoolFunc.product_estimate
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:12.634163+00:00
-- url     : https://prove2.me/submissions/82a7260a-f746-4714-a0af-7dfb75479e89

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors

section

theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

namespace Finset

theorem prod_le_prod₀ {ι R : Type*} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R]
    [PosMulMono R] {f g : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  Finset.prod_le_prod h0 h1

end Finset

end

section

namespace SymBoolFunc

open Complex

open scoped Real

open Finset in
/-- The combinatorics of the product estimate `eq:product-estimate`: removed factors are at most
`c g(λ_i)` when `λ_i` is in the separated set and at most `c` otherwise; retained factors are at
most `g`; and `g ≥ 1` on the separated set, whose product of `g` is at most `B`. -/
theorem product_estimate__sol {K : ℕ} (lam : Fin K → ℂ) (p : ℂ → Prop) [DecidablePred p]
    (Rs Na : Multiset ℂ) (g fac : ℂ → ℝ) (rem : Fin K → ℝ) {c B : ℝ} (hc : 1 ≤ c)
    (hsub : Na + (univ.val.map lam).filter p ≤ Rs) (hg1 : ∀ a ∈ Rs, 1 ≤ g a)
    (hB : (Rs.map g).prod ≤ B) (hfac0 : ∀ a ∈ Na, 0 ≤ fac a) (hfac : ∀ a ∈ Na, fac a ≤ g a)
    (hrem0 : ∀ i, 0 ≤ rem i) (hrem1 : ∀ i, p (lam i) → rem i ≤ c * g (lam i))
    (hrem2 : ∀ i, ¬ p (lam i) → rem i ≤ c) :
    (∏ i, rem i) * (Na.map fac).prod ≤ c ^ K * B := by
  have hc0 : 0 ≤ c := by linarith
  have hgRs : ∀ a ∈ Na + (univ.val.map lam).filter p, 1 ≤ g a := fun a ha ↦ hg1 a
    (Multiset.mem_of_le hsub ha)
  -- removed factors
  have hR : ∏ i, rem i ≤ c ^ K * (((univ.val.map lam).filter p).map g).prod := by
    have h1 : ∀ i ∈ (univ : Finset (Fin K)), rem i ≤ c * (if p (lam i) then g (lam i) else 1) := by
      intro i _
      by_cases h : p (lam i)
      · rw [ite_eq_left h]; exact hrem1 i h
      · rw [ite_eq_right h, mul_one]; exact hrem2 i h
    calc ∏ i, rem i ≤ ∏ i, c * (if p (lam i) then g (lam i) else 1) :=
          Finset.prod_le_prod₀ (fun i _ ↦ hrem0 i) h1
      _ = c ^ K * ∏ i, (if p (lam i) then g (lam i) else 1) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      _ = c ^ K * (((univ.val.map lam).filter p).map g).prod := by
          congr 1
          rw [prod_ite, prod_const_one, mul_one, Multiset.filter_map, Multiset.map_map,
            prod_eq_multiset_prod, filter_val]
          rfl
  have hN : (Na.map fac).prod ≤ (Na.map g).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ hfac0 hfac
  have hsplit : (Na.map g).prod * (((univ.val.map lam).filter p).map g).prod ≤ B := by
    rw [← Multiset.prod_add, ← Multiset.map_add]
    obtain ⟨T, hT⟩ := Multiset.le_iff_exists_add.mp hsub
    have hT1 : 1 ≤ (T.map g).prod := by
      have hT' : ∀ a ∈ T, 1 ≤ g a := fun a ha ↦
        hg1 a (by rw [hT]; exact Multiset.mem_add.mpr (Or.inr ha))
      clear hT
      induction T using Multiset.induction with
      | empty => simp
      | cons a T ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        have h1 := hT' a (Multiset.mem_cons_self a T)
        have h2 := ih fun b hb ↦ hT' b (Multiset.mem_cons_of_mem hb)
        nlinarith
    have hpos : 0 ≤ ((Na + (univ.val.map lam).filter p).map g).prod :=
      Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx; linarith [hgRs a ha]
    calc ((Na + (univ.val.map lam).filter p).map g).prod
        ≤ ((Na + (univ.val.map lam).filter p).map g).prod * (T.map g).prod :=
          le_mul_of_one_le_right hpos hT1
      _ = (Rs.map g).prod := by
          rw [hT, Multiset.map_add, Multiset.prod_add, Multiset.map_add, Multiset.prod_add,
            Multiset.map_add, Multiset.prod_add]
      _ ≤ B := hB
  have hgN : 0 ≤ (Na.map g).prod := Multiset.prod_nonneg fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    linarith [hgRs a (Multiset.mem_add.mpr (Or.inl ha))]
  have hgR : 0 ≤ (((univ.val.map lam).filter p).map g).prod := Multiset.prod_nonneg fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    linarith [hgRs a (Multiset.mem_add.mpr (Or.inr ha))]
  calc (∏ i, rem i) * (Na.map fac).prod
      ≤ (c ^ K * (((univ.val.map lam).filter p).map g).prod) * (Na.map g).prod :=
        mul_le_mul hR hN (Multiset.prod_nonneg fun x hx ↦ by
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx; exact hfac0 a ha) (by positivity)
    _ = c ^ K * ((Na.map g).prod * (((univ.val.map lam).filter p).map g).prod) := by ring
    _ ≤ c ^ K * B := mul_le_mul_of_nonneg_left hsplit (by positivity)

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.product_estimate__sol := @SymBoolFunc.product_estimate__sol
