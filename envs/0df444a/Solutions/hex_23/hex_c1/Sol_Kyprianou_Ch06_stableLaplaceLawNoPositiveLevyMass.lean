-- Prove2me | solution 1 for Kyprianou.Ch06.stableLaplaceLawNoPositiveLevyMass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:54:24.61964+00:00
-- url     : https://prove2.me/submissions/a19d1c77-384b-477c-8480-bdf6baad0f3a

import Theorems.hex_4d.hex_3f.Thm_Kyprianou_Ch06_stablePositiveSmallTimeTestsV1
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_32.hex_30.Thm_Kyprianou_Ch02_canonicalMarginalSmallTimeDataV2
import Theorems.hex_98.hex_74.Thm_Kyprianou_Ch02_boundedContinuousNegativeCutoffV1
import Theorems.hex_15.hex_46.Thm_Kyprianou_Ch02_levyBoundedContinuousVanishingNearZeroIntegrableV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (alpha : ℝ) (ha : 0 < alpha)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : ℝ), 0 ≤ lambda →
      (∫ w, Real.exp (lambda * X t w) ∂P) =
        Real.exp ((t : ℝ) * lambda ^ alpha))
    (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu) :
    nu (Ici (0 : ℝ)) = 0 := by
  obtain ⟨T,_,_,hnu,hLK⟩ := Kyprianou.Ch06.Bridges.tripletToPublished
    P X b sigma2 nu hX.1 hTriplet
  let M (t : {t : ℝ // 0 < t}) : ProbabilityMeasure ℝ :=
    ⟨P.map (X (Real.toNNReal t.val)),
      Measure.isProbabilityMeasure_map (hX.1 _).aemeasurable⟩
  have hM (t : {t : ℝ // 0 < t}) (xi : ℝ) :
      charFun (M t : Measure ℝ) xi =
        Complex.exp ((t.val : ℂ) * Kyprianou.Ch01.levyTripleExponent T xi) := by
    change charFun (P.map (X (Real.toNNReal t.val))) xi = _
    rw [hLK,Real.coe_toNNReal _ t.property.le]
  obtain ⟨r,br,sr,ts,hr,hatom,ht,hb,hs,hd,hg,hjump⟩ :=
    Kyprianou.Ch02.canonicalMarginalSmallTimeDataV2 M T hM
  let u : ℕ → NNReal := fun n => (ts n).val.toNNReal
  have hu (n : ℕ) : (u n : ℝ) = (ts n).val :=
    Real.coe_toNNReal _ (ts n).property.le
  have hup (n : ℕ) : 0 < u n := Real.toNNReal_pos.mpr (ts n).property
  have hut : Tendsto (fun n => (u n : ℝ)) atTop (nhds 0) := by
    simpa only [hu] using ht
  have hn : ∀ᵐ x ∂T.levyMeasure, x ≤ 0 := by
    have hc (delta : ℝ) (hdelta : 0 < delta) :
        ∀ᵐ x ∂T.levyMeasure, x ≤ delta := by
      obtain ⟨g,hg0,hgzero,hgpos⟩ :=
        Kyprianou.Ch02.boundedContinuousNegativeCutoffV1 delta hdelta
      let f := g.compContinuous ⟨fun x : ℝ => -x,continuous_neg⟩
      have hf0 (x : ℝ) : 0 ≤ f x := hg0 _
      have hfzero (x : ℝ) (hx : x ≤ delta) : f x = 0 := by
        exact hgzero (-x) (by linarith)
      have hfpos (x : ℝ) (hx : delta < x) : 0 < f x :=
        hgpos (-x) (by linarith)
      have hv (x : ℝ) (hx : |x| < delta) : f x = 0 :=
        hfzero x (abs_lt.mp hx).2.le
      have hlim := hjump f ⟨delta,hdelta,hv⟩
      have hzero := stablePositiveSmallTimeTestsV1 P X alpha ha hX hStable
        u hup hut delta hdelta f hf0 hfzero
      have heq (n : ℕ) : ((ts n).val)⁻¹ * (∫ x, f x ∂(M (ts n) : Measure ℝ)) =
          ((u n : ℝ))⁻¹ * (∫ w, f (X (u n) w) ∂P) := by
        change (ts n).val⁻¹ * (∫ x, f x ∂P.map (X (u n))) = _
        rw [integral_map (hX.1 _).aemeasurable f.continuous.aestronglyMeasurable,hu]
      simp_rw [heq] at hlim
      have hzi : (∫ x, f x ∂T.levyMeasure) = 0 :=
        tendsto_nhds_unique hlim hzero
      have hfi := Kyprianou.Ch02.levyBoundedContinuousVanishingNearZeroIntegrableV1
        T.levyMeasure T.levyMeasure_isLevyMeasure f delta hdelta hv
      have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf0) hfi).1 hzi
      filter_upwards [hae] with x hx
      by_contra! hneg
      exact (ne_of_gt (hfpos x hneg)) hx
    have hall : ∀ᵐ x ∂T.levyMeasure, ∀ n : ℕ, x ≤ 1/(n+1 : ℝ) := by
      rw [ae_all_iff]
      exact fun n => hc _ (by positivity)
    filter_upwards [hall] with x hx
    by_contra! hpos
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hpos
    exact (not_lt_of_ge (hx n)) hn
  have hzero : T.levyMeasure (Ioi (0 : ℝ)) = 0 := by
    rw [ae_iff] at hn
    have he : {x : ℝ | ¬ x ≤ 0} = Ioi 0 := by ext x; simp [not_le]
    rwa [he] at hn
  rw [← hnu,show Ici (0 : ℝ) = Ioi 0 ∪ {0} by ext x; simp [le_iff_lt_or_eq,eq_comm]]
  apply le_antisymm _ bot_le
  calc
    _ ≤ T.levyMeasure (Ioi 0) + T.levyMeasure {0} := measure_union_le _ _
    _ = 0 := by rw [hzero,T.levyMeasure_isLevyMeasure.1,add_zero]
