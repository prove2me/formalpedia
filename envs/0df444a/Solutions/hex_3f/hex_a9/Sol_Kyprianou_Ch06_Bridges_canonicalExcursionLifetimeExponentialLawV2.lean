-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionLifetimeExponentialLawV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:15:43.098964+00:00
-- url     : https://prove2.me/submissions/66f222a5-a65a-4449-96b4-deddd2d6ab32

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_e1.hex_ef.Thm_Kyprianou_Ch06_ascendingLadderSubordinatorDichotomyV3
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    ∃ q : Real, 0 ≤ q ∧
      (∀ t : NNReal, P {w | (t : WithTop NNReal) < totalLocalTimeV2 L w} =
        ENNReal.ofReal (Real.exp (-q * (t : Real)))) ∧
      (P {w | ¬ BddAbove (Set.range (fun t : NNReal => X t w))} = 1 → q = 0) ∧
      (P {w | BddAbove (Set.range (fun t : NNReal => X t w))} = 1 →
        P {w | ∀ t : NNReal, X t w = 0} ≠ 1 → 0 < q) := by
  classical
  let B := {w | BddAbove (Set.range (fun t : NNReal => X t w))}
  have hd := ascendingLadderSubordinatorDichotomyV3 P F X L hX hLocal hComplete
    hAdapted hIndependentOfPast
  dsimp only at hd
  obtain ⟨hm,_,_,hcases,hUnb,hB⟩ := hd
  have hEq (w : Omega) : totalLocalTimeV2 L w = sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' univ) := by
    rw [totalLocalTimeV2, iSup, image_univ]
  have hzlaw (h : ∀ᵐ w ∂P, totalLocalTimeV2 L w = ⊤) :
      ∀ t : NNReal, P {w | (t : WithTop NNReal) < totalLocalTimeV2 L w} =
        ENNReal.ofReal (Real.exp (-(0:Real) * (t : Real))) := by
    intro t
    have he : {w | (t : WithTop NNReal) < totalLocalTimeV2 L w} =ᵐ[P] (univ : Set Omega) := by
      filter_upwards [h] with w hw
      change ((t : WithTop NNReal) < totalLocalTimeV2 L w) = True
      rw [hw]
      exact eq_true (WithTop.coe_lt_top t)
    rw [measure_congr he,measure_univ]
    simp
  have hcompl (hb : P B = 1)
      (h : P {w | ¬ BddAbove (Set.range (fun t : NNReal => X t w))} = 1) : False := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense NNReal
    let S := insert 0 D
    have hSc : S.Countable := hDc.insert 0
    have hSd : Dense S := hDd.mono (Set.subset_insert _ _)
    letI : Countable S := hSc.to_subtype
    letI : Nonempty S := ⟨⟨0, Set.mem_insert _ _⟩⟩
    obtain ⟨d, hd⟩ := exists_surjective_nat S
    let C (m n : Nat) : Set Omega := {w | ∀ i : Fin n, X (d i.val).val w ≤ (m : Real)}
    let E (A : Nat → Nat → Set Omega) := ⋃ m, ⋂ n, A m n
    have hDenseBound (f : NNReal → Real)
        (hr : ∀ t, ContinuousWithinAt f (Ici t) t) :
        BddAbove (Set.range f) ↔ ∃ m : Nat, ∀ i : Nat, f (d i).val ≤ (m : Real) := by
      constructor
      · rintro ⟨b, hb⟩
        obtain ⟨m, hm⟩ := exists_nat_gt b
        exact ⟨m, fun i => (hb ⟨(d i).val, rfl⟩).trans hm.le⟩
      · rintro ⟨m, hm⟩
        refine ⟨(m : Real), ?_⟩
        rintro _ ⟨t, rfl⟩
        by_contra h
        have hp := (hr t).preimage_mem_nhdsWithin (Ioi_mem_nhds (lt_of_not_ge h))
        obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
        obtain ⟨r, htr, hvr⟩ := exists_Ico_subset_of_mem_nhds hV
          ⟨t + 1, by simp⟩
        obtain ⟨u, hu, hur⟩ := hSd.exists_mem_open isOpen_Ioo
          (by obtain ⟨v, hv, hv'⟩ := exists_between htr; exact ⟨v, hv, hv'⟩)
        have hfu : (m : Real) < f u := hsub ⟨hvr ⟨hur.1.le, hur.2⟩, hur.1.le⟩
        obtain ⟨i, hi⟩ := hd ⟨u, hu⟩
        exact (not_lt_of_ge (hm i)) (by simpa [hi] using hfu)
    have hE (A : Nat → Nat → Set Omega) (w : Omega)
        (g : Nat → Real)
        (hA : ∀ m n, w ∈ A m n ↔ ∀ i : Fin n, g i.val ≤ (m : Real)) :
        w ∈ E A ↔ ∃ m : Nat, ∀ i : Nat, g i ≤ (m : Real) := by
      simp only [E, mem_iUnion, mem_iInter, hA]
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨m, fun i => hm (i+1) ⟨i, Nat.lt_succ_self i⟩⟩
      · rintro ⟨m, hm⟩
        exact ⟨m, fun n i => hm i.val⟩
    have hC : {w | BddAbove (Set.range (fun t => X t w))} =ᵐ[P] E C := by
      filter_upwards [hX.2.2.2.2] with w hw
      apply propext
      exact (hDenseBound _ (fun t => (hw t).1)).trans
        (hE C w _ (fun m n => Iff.rfl)).symm
    have hEC : MeasurableSet (E C) := by
      apply MeasurableSet.iUnion
      intro m
      apply MeasurableSet.iInter
      intro n
      rw [show C m n = ⋂ i : Fin n, {w | X (d i.val).val w ≤ (m:Real)} from by ext w; simp [C]]
      exact MeasurableSet.iInter (fun i : Fin n =>
        measurableSet_le (hX.1 (d i.val).val) measurable_const)
    have hBC : P (E C) = 1 := (measure_congr hC).symm.trans hb
    have h' : P (E C)ᶜ = 1 := (measure_congr hC.compl).symm.trans h
    rw [measure_compl hEC (by simp),hBC,measure_univ,tsub_self] at h'
    exact zero_ne_one h'
  rcases hcases with h0 | h1
  · have hfinite := (hUnb h0).1
    have htop : ∀ᵐ w ∂P, totalLocalTimeV2 L w = ⊤ := by
      filter_upwards [hfinite] with w hw
      by_contra hn
      obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp hn
      have hle (t : NNReal) : L t w ≤ b := by
        have h := le_iSup (fun t : NNReal => (L t w : WithTop NNReal)) t
        change (L t w : WithTop NNReal) ≤ totalLocalTimeV2 L w at h
        rw [← hb] at h
        exact WithTop.coe_le_coe.mp h
      have hlt := (WorkerC.inverseClockSurvivalAndMonotonicity L w).2 b |>.mpr (hw b)
      rw [← hEq w,← hb] at hlt
      exact (lt_irrefl _ hlt)
    refine ⟨0,le_rfl,hzlaw htop,fun _ => rfl,?_⟩
    intro h _
    exact False.elim (zero_ne_one (h0.symm.trans h))
  · rcases hB h1 with hz | ⟨q,hq,hs,_⟩
    · have htop : ∀ᵐ w ∂P, totalLocalTimeV2 L w = ⊤ := by
        filter_upwards [hz.2.1] with w hw
        rw [hEq]
        exact hw
      exact ⟨0,le_rfl,hzlaw htop,fun _ => rfl,fun _ h => False.elim (h hz.1)⟩
    · refine ⟨q,hq.le,?_,fun h => False.elim (hcompl h1 h),fun _ _ => hq⟩
      intro t
      simpa only [hEq] using hs t
