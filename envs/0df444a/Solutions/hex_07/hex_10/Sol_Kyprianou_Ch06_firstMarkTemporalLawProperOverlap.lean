-- Prove2me | solution 1 for Kyprianou.Ch06.firstMarkTemporalLawProperOverlap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:16:36.30007+00:00
-- url     : https://prove2.me/submissions/a48697b4-b503-4b6a-bffd-cc76943c08be

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Independence.Basic
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Theorems.hex_8e.hex_b5.Thm_Kyprianou_Ch06_positiveFirstMarkNullIntersectionCase
import Theorems.hex_39.hex_c2.Thm_Kyprianou_Ch06_positiveFirstMarkFullMeasureIntersectionCase
import Theorems.hex_90.hex_56.Thm_Kyprianou_Ch06_Bridges_disjointMarkedArrivalClockLawsV1
import Theorems.hex_6a.hex_86.Thm_Kyprianou_Ch06_Bridges_independentPositiveExtendedClocksWinningLawV1
import Theorems.hex_e1.hex_03.Thm_Kyprianou_Ch06_exponentialProductWinningTailIntegralV1
import Theorems.hex_ad.hex_cb.Thm_Kyprianou_Ch06_firstMarkENNRealCompetingRateTail
import Theorems.hex_57.hex_5f.Thm_Kyprianou_Ch06_firstMarkCompetingRegionIntensitySplit
import Theorems.hex_ea.hex_b3.Thm_Kyprianou_Ch06_markedFirstArrivalFiniteAlmostSurely
import Theorems.hex_65.hex_dc.Thm_Kyprianou_Ch06_firstMarkMembershipIffWinningClockAlmostSurely
import Theorems.hex_46.hex_bf.Thm_Kyprianou_Ch06_firstArrivalPartitionedByMarkMembership
import Theorems.hex_60.hex_ff.Thm_Kyprianou_Ch06_firstMarkedPoissonArrivalLaw
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (n : Measure E)
    (N : Omega → NNReal → Set E → Nat)
    (A : Set E) (firstMark : Omega → Option E)
    (hPPP : IsMarkedPoissonPointProcess P n N)
    (hA : MeasurableSet A)
    (hFinite : n A < ⊤)
    (hMark : ∀ᵐ omega ∂P,
      let sigma : WithTop NNReal :=
        sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t : NNReal | 0 < t ∧ 0 < N omega t A})
      (sigma = ⊤ → firstMark omega = none) ∧
      (sigma ≠ ⊤ → ∃ x : E,
        firstMark omega = some x ∧ x ∈ A ∧
        0 < N omega (sigma.untopD 0) {x}))    (hRate : 0 < n A) (t : NNReal) (C : Set E)
    (_hOverlap : ¬ Disjoint C A) (_hProper : ¬ A ⊆ C)
    (hC : MeasurableSet C) :
P {omega | firstMark omega ∈ (some '' C) ∧ (t : WithTop NNReal) < sInf ((fun v : NNReal => (v : WithTop NNReal)) '' {v : NNReal | 0 < v ∧ 0 < N omega v A})} =
      (n (C ∩ A) / n A) * P {omega | (t : WithTop NNReal) < sInf ((fun v : NNReal => (v : WithTop NNReal)) '' {v : NNReal | 0 < v ∧ 0 < N omega v A})} := by
  by_cases h0 : n (C ∩ A) = 0
  · have hh := positiveFirstMarkNullIntersectionCase P n N A firstMark hPPP hA hFinite hMark
      hRate 0 Fin.elim0 Fin.elim0 Fin.elim0 t C h0 (fun i => Fin.elim0 i) hC
    simpa using hh
  by_cases h1 : n (A \ C) = 0
  · have hh := positiveFirstMarkFullMeasureIntersectionCase P n N A firstMark hPPP hA hFinite hMark
      hRate 0 Fin.elim0 Fin.elim0 Fin.elim0 t C h1 (fun i => Fin.elim0 i) hC
    simpa using hh
  let B := A ∩ C
  let D := A \ C
  have hBA : B ⊆ A := inter_subset_left
  have hDA : D ⊆ A := sdiff_subset
  have hFB : n B < ⊤ := (measure_mono hBA).trans_lt hFinite
  have hFD : n D < ⊤ := (measure_mono hDA).trans_lt hFinite
  have hB : MeasurableSet B := hA.inter hC
  have hD : MeasurableSet D := hA.diff hC
  have hBD : Disjoint B D := disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  let f : Omega → WithTop NNReal := fun w =>
    sInf ((fun u : NNReal => (u : WithTop NNReal)) '' {u | 0 < u ∧ 0 < N w u B})
  let g : Omega → WithTop NNReal := fun w =>
    sInf ((fun u : NNReal => (u : WithTop NNReal)) '' {u | 0 < u ∧ 0 < N w u D})
  obtain ⟨hf,hg,hi,hfa,hgb,hpos⟩ :=
    Bridges.disjointMarkedArrivalClockLawsV1 P n N hPPP B D hB hD hBD hFB hFD
  have ha : 0 < (n B).toReal :=
    ENNReal.toReal_pos (by simpa only [B, inter_comm] using h0) hFB.ne
  have hb : 0 < (n D).toReal := ENNReal.toReal_pos h1 hFD.ne
  obtain ⟨hnotie,hwin⟩ := Bridges.independentPositiveExtendedClocksWinningLawV1
    P f g hf hg (n B).toReal (n D).toReal ha hb hfa hgb hi
  have hfin : ∀ᵐ w ∂P, sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
      {u | 0 < u ∧ 0 < N w u A}) ≠ ⊤ := by
    rw [ae_iff]
    simpa only [not_not] using
      markedFirstArrivalFiniteAlmostSurely P n N A firstMark hPPP hA hFinite hRate hMark
  have hmem := firstMarkMembershipIffWinningClockAlmostSurely P n N A C firstMark hPPP hMark hfin hnotie
  have hmin := firstArrivalPartitionedByMarkMembership P n N hPPP A C
  calc
    _ = P {w | (t : WithTop NNReal) < f w ∧ f w < g w} := by
      apply measure_congr
      filter_upwards [hmem,hmin] with w hw hm
      apply propext
      change (firstMark w ∈ some '' C ∧ (t : WithTop NNReal) <
        sInf ((fun u : NNReal => (u : WithTop NNReal)) '' {u | 0 < u ∧ 0 < N w u A})) ↔ _
      rw [hw,hm]
      change (f w < g w ∧ (t : WithTop NNReal) < min (f w) (g w)) ↔ _
      rw [lt_min_iff]
      constructor
      · rintro ⟨hfg,htf,_⟩; exact ⟨htf,hfg⟩
      · rintro ⟨htf,hfg⟩; exact ⟨hfg,htf,htf.trans hfg⟩
    _ = _ := by
      rw [hwin t, exponentialProductWinningTailIntegralV1 _ _ _ ha hb t.coe_nonneg]
      rw [(firstMarkCompetingRegionIntensitySplit n A C hC hFinite).2]
      rw [firstMarkENNRealCompetingRateTail n A C hC hFinite (by simpa only [inter_comm] using pos_iff_ne_zero.mpr h0)]
      rw [firstMarkedPoissonArrivalLaw P n N A firstMark hPPP hA hFinite hMark t, inter_comm]
