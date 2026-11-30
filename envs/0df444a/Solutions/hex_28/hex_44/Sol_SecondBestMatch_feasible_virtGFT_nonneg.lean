-- Prove2me | solution 1 for SecondBestMatch.feasible_virtGFT_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:51:57.909994+00:00
-- url     : https://prove2.me/submissions/9a41ab32-c2ec-46d0-b31b-b97ee1891348

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_63.hex_48.Def_SecondBestMatch_IsFiniteSupportMarket
import Definitions.hex_be.hex_09.Def_SecondBestMatch_IsSBFeasible
import Definitions.hex_1b.hex_b4.Def_SecondBestMatch_InPolytope
import Definitions.hex_7d.hex_97.Def_SecondBestMatch_virtGFT
import Theorems.hex_b3.hex_89.Thm_SecondBestMatch_lemma_3_2
import Theorems.hex_ce.hex_c9.Thm_SecondBestMatch_finiteSupport_ae_integrable

open MeasureTheory Set MatchingGFT.TightE

namespace SecondBestMatch.L32FAux

theorem atom_unit (μ : Measure ℝ) [IsProbabilityMeasure μ] (hu : μ (Icc 0 1) = 1) {x : ℝ}
    (hx : x ∈ atoms μ) : x ∈ Icc (0 : ℝ) 1 := by
  by_contra h
  have h1 : μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc (measure_ne_top _ _), hu, measure_univ]; simp
  have : μ {x} ≤ μ (Icc (0 : ℝ) 1)ᶜ := measure_mono (by simpa using h)
  rw [h1] at this
  exact absurd hx (by simp only [atoms, Set.mem_ofPred_eq, not_lt]; exact this)

theorem mono_of_ic {X P : ℝ → ℝ} {v v' : ℝ} (hvv' : v ≤ v')
    (h1 : v * X v' - P v' ≤ v * X v - P v) (h2 : v' * X v - P v ≤ v' * X v' - P v') :
    X v ≤ X v' := by
  rcases hvv'.lt_or_eq with h | h
  · nlinarith
  · rw [h]

end SecondBestMatch.L32FAux

open MatchingGFT.TightE SecondBestMatch

theorem solution {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B]
    [DecidableEq S] (m : Market B S) (hm : IsUnitMarket m) (hfs : IsFiniteSupportMarket m)
    (A : Mechanism B S) (hA : IsSBFeasible m A) :
    InPolytope m A.alloc ∧ 0 ≤ virtGFT m A.alloc := by
  obtain ⟨hadm, hbic, hir, hbb⟩ := hA
  obtain ⟨hae, hint⟩ := SecondBestMatch.finiteSupport_ae_integrable m hm hfs
  haveI : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hm.1.buyerLaw_valid i).1
  haveI : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hm.1.sellerLaw_valid j).1
  have hcube : ∀ t, IsSupportProfile m t → InUnitCube t := fun t ht =>
    ⟨fun i => L32FAux.atom_unit _ (hm.2.1 i) (ht.1 i),
      fun j => L32FAux.atom_unit _ (hm.2.2 j) (ht.2 j)⟩
  have hpoly : InPolytope m A.alloc := by
    refine ⟨fun t ht M => hadm.alloc_nonneg t (hcube t ht) M,
      fun t ht M hM => hadm.alloc_feasible t (hcube t ht) M hM,
      fun t ht => hadm.alloc_sum t (hcube t ht), ?_, ?_⟩
    · intro i v hv v' hv' hvv'
      have hu := L32FAux.atom_unit _ (hm.2.1 i) hv
      have hu' := L32FAux.atom_unit _ (hm.2.1 i) hv'
      exact L32FAux.mono_of_ic (X := fun z => interimBuyerService m A.alloc i z)
        (P := fun z => interimPay m A i z) hvv' (hbic.1 i v hu v' hu') (hbic.1 i v' hu' v hu)
    · intro j c hc c' hc' hcc'
      have hu := L32FAux.atom_unit _ (hm.2.2 j) hc
      have hu' := L32FAux.atom_unit _ (hm.2.2 j) hc'
      have h1 := hbic.2 j c hu c' hu'
      have h2 := hbic.2 j c' hu' c hu
      rcases hcc'.lt_or_eq with h | h
      · nlinarith
      · rw [h]
  refine ⟨hpoly, ?_⟩
  have h1 := (SecondBestMatch.lemma_3_2 m hm hfs A.alloc hpoly).1 A hadm hbic hir
    (fun t _ M => rfl)
  have h0 : ∫ t, (∑ i, A.pay t i - ∑ j, A.recv t j) ∂typeMeasure m = 0 := by
    have : ∀ᵐ t ∂typeMeasure m, (∑ i, A.pay t i - ∑ j, A.recv t j) = 0 := by
      filter_upwards [hae] with t ht
      rw [hbb t ht.2, sub_self]
    rw [integral_congr_ae this, integral_zero]
  linarith
