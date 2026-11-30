-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.indexedContactRawPathFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:36:25.734101+00:00
-- url     : https://prove2.me/submissions/a6e4e1f9-9ef6-4dcd-aeae-913c386a8862

import Theorems.hex_43.hex_b3.Thm_Kyprianou_Ch06_WorkerC_denseDelayedContactCount
import Theorems.hex_3d.hex_15.Thm_Kyprianou_Ch06_WorkerC_delayedContactRawPathFunctional
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- The entire indexed chronological contact sequence is almost surely a
measurable function of the raw Lévy coordinate path. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F)
    (hF : IsFiltration (fun t => F t) ∧ IsRightContinuousFiltration (fun t => F t))
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (d : Nat → NNReal) (hd : Dense (range d)) (hpos : ∀ j, 0 < d j)
    (hFin : ∀ᵐ w ∂P, ∀ t : NNReal,
      ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).Finite) :
    ∃ H : (NNReal → Real) → Nat → WithTop NNReal, Measurable H ∧
      (∀ᵐ w ∂P, ∀ n, H (fun t => X t w) n =
        sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard})) := by
  classical
  choose G hG hEq using fun j => Kyprianou.Ch06.WorkerC.delayedContactRawPathFunctional
    P F X hX hNatural hF hComplete hAdapted (d j)
  let H (z : NNReal → Real) (n : Nat) : WithTop NNReal :=
    ⨅ q : ℚ≥0, if ∃ v : Fin n → Nat,
      Injective (fun i => G (v i) z) ∧
      ∀ i, G (v i) z ≤ ((q : NNReal) : WithTop NNReal)
      then ((q : NNReal) : WithTop NNReal) else ⊤
  have hH : Measurable H := by
    apply measurable_pi_lambda
    intro n
    apply Measurable.iInf
    intro q
    apply Measurable.ite
    · rw [show {z : NNReal → Real | ∃ v : Fin n → Nat,
          Injective (fun i => G (v i) z) ∧
          ∀ i, G (v i) z ≤ ((q : NNReal) : WithTop NNReal)} =
          ⋃ v : Fin n → Nat, (⋂ i : Fin n, ⋂ j : Fin n,
            {z | G (v i) z = G (v j) z → i = j}) ∩
            (⋂ i : Fin n, {z | G (v i) z ≤ ((q : NNReal) : WithTop NNReal)}) from by
        ext z; simp [Function.Injective]]
      apply MeasurableSet.iUnion
      intro v
      apply MeasurableSet.inter
      · apply MeasurableSet.iInter
        intro i
        apply MeasurableSet.iInter
        intro j
        by_cases hij : i = j
        · simp [hij]
        · simpa only [hij,imp_false,Set.compl_setOf] using
            (measurableSet_eq_fun (hG (v i)) (hG (v j))).compl
      · exact MeasurableSet.iInter fun i => measurableSet_le (hG (v i)) measurable_const
    · exact measurable_const
    · exact measurable_const
  refine ⟨H,hH,?_⟩
  filter_upwards [ae_all_iff.mpr hEq,hFin] with w hw hf
  intro n
  let C : Set NNReal := {r | X r w = runningMaximum X r w}
  let T : WithTop NNReal := sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
    {t | n ≤ (C ∩ Ioc 0 t).ncard})
  let R (j : Nat) : WithTop NNReal :=
    sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | d j ≤ t ∧ t ∈ C})
  have he (j : Nat) : G j (fun t => X t w) = R j := (hw j).1
  have hAtt : ∀ j, R j ≠ ⊤ → (R j).untopD 0 ∈ C ∧ d j ≤ (R j).untopD 0 := by
    intro j hj
    have h := (hw j).2 hj
    exact ⟨h.2,h.1⟩
  have hq (q : NNReal) : n ≤ (C ∩ Ioc 0 q).ncard ↔ ∃ v : Fin n → Nat,
      Injective (fun i => G (v i) (fun t => X t w)) ∧
      ∀ i, G (v i) (fun t => X t w) ≤ (q : WithTop NNReal) := by
    simpa only [he] using
      Kyprianou.Ch06.WorkerC.denseDelayedContactCount C d hd hpos hf q n hAtt
  change H (fun t => X t w) n = T
  change (⨅ q : ℚ≥0, if (∃ v : Fin n → Nat,
    Injective (fun i => G (v i) (fun t => X t w)) ∧
    ∀ i, G (v i) (fun t => X t w) ≤ ((q : NNReal) : WithTop NNReal))
    then ((q : NNReal) : WithTop NNReal) else ⊤) = T
  simp only [← hq]
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    by_contra! hn
    obtain ⟨b,htb,hb⟩ := exists_between hn
    have hbt : b ≠ ⊤ := ne_of_lt (hb.trans_le le_top)
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hbt
    have htr : t < r := WithTop.coe_lt_coe.mp (htb.trans_eq hr.symm)
    obtain ⟨q,htq,hqr,_⟩ :=
      AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
        (fun _ : NNReal => (1 : Real)) t r htr zero_lt_one continuousWithinAt_const
    have hm := (Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths C hf (fun _ => 0)).1
    have hnq : n ≤ (C ∩ Ioc 0 (q : NNReal)).ncard := ht.trans (hm htq.le)
    have hh := iInf_le (fun q : ℚ≥0 => if n ≤ (C ∩ Ioc 0 (q : NNReal)).ncard
      then ((q : NNReal) : WithTop NNReal) else ⊤) q
    rw [if_pos hnq] at hh
    exact (not_lt_of_ge hh) ((WithTop.coe_lt_coe.mpr hqr).trans_eq hr |>.trans hb)
  · apply le_iInf
    intro q
    split_ifs with hq
    · exact sInf_le ⟨(q : NNReal),hq,rfl⟩
    · exact le_top
