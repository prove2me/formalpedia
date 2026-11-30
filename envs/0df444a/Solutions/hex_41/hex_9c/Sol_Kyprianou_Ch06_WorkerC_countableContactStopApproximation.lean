-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.countableContactStopApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:20:59.905533+00:00
-- url     : https://prove2.me/submissions/20edfa80-70be-4ec3-99e8-7335af881183

import Theorems.hex_83.hex_c0.Thm_Kyprianou_Ch06_WorkerC_finiteObservationContactStoppingTime
import Mathlib.Topology.Order.MonotoneConvergence
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Finite raw-filtration observation stops decrease to the infimum of
the eligible countable observations, including the infinite case. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F) (D : Set NNReal) (hD : D.Countable)
    (E A : NNReal → Set Omega)
    (hE : ∀ t, @MeasurableSet Omega (F t) (E t))
    (hA : ∀ t, @MeasurableSet Omega (F t) (A t))
    (T : Omega → WithTop NNReal)
    (hApprox : ∀ᵐ w ∂P,
      (∀ t ∈ D, w ∈ E t → T w ≤ (t : WithTop NNReal)) ∧
      (∀ a : NNReal, T w < (a : WithTop NNReal) →
        ∃ t ∈ D, t < a ∧ w ∈ E t)) :
    ∃ R : Nat → Omega → WithTop NNReal,
      (∀ n, IsStopTime F (R n)) ∧
      (∀ w, Antitone (fun n => R n w)) ∧
      (∀ n w, R n w ≠ ⊤ → ∃ t ∈ D, R n w = (t : WithTop NNReal) ∧ w ∈ E t) ∧
      (∀ n, @MeasurableSet Omega (InformationAtStop F (R n))
        {w | R n w ≠ ⊤ ∧ w ∈ A ((R n w).untopD 0)}) ∧
      ∀ᵐ w ∂P, (∀ n, T w ≤ R n w) ∧ Tendsto (fun n => R n w) atTop (nhds (T w)) := by
  classical
  have hG : ∃ G : Nat → Finset NNReal, Monotone G ∧
      (∀ n, (G n : Set NNReal) ⊆ D) ∧ ∀ t ∈ D, ∃ n, t ∈ G n := by
    by_cases h : D.Nonempty
    · letI : Countable D := hD.to_subtype
      letI : Nonempty D := ⟨⟨h.choose,h.choose_spec⟩⟩
      obtain ⟨d,hd⟩ := exists_surjective_nat D
      let G (n : Nat) := (Finset.range (n+1)).image (fun k => (d k).val)
      refine ⟨G,?_,?_,?_⟩
      · intro n m hnm
        exact Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hnm))
      · intro n t ht
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
        exact (d i).property
      · intro t ht
        obtain ⟨n,hn⟩ := hd ⟨t,ht⟩
        exact ⟨n,Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n),
          congrArg Subtype.val hn⟩⟩
    · have he : D = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      exact ⟨fun _ => ∅,monotone_const,by simp,by simp [he]⟩
  obtain ⟨G,hG,hGD,hcover⟩ := hG
  let R (n : Nat) (w : Omega) := (G n).inf
    (fun t => @ite (WithTop NNReal) (w ∈ E t) (Classical.propDecidable _) (t : WithTop NNReal) ⊤)
  have hStop (n : Nat) := Kyprianou.Ch06.WorkerC.finiteObservationContactStoppingTime
    F hF (G n) E A hE hA
  have hAtt (n : Nat) (w : Omega) (hw : R n w ≠ ⊤) :
      ∃ t ∈ G n, R n w = (t : WithTop NNReal) ∧ w ∈ E t := (hStop n).2.1 w hw
  have hAnti (w : Omega) : Antitone (fun n => R n w) := by
    intro n m hnm
    apply Finset.le_inf
    intro t ht
    exact Finset.inf_le (hG hnm ht)
  refine ⟨R,fun n => (hStop n).1,hAnti,?_,?_,?_⟩
  · intro n w hw
    obtain ⟨t,ht,he,he'⟩ := hAtt n w hw
    exact ⟨t,hGD n ht,he,he'⟩
  · intro n
    have he : {w | R n w ≠ ⊤ ∧ w ∈ A ((R n w).untopD 0)} =
        {w | ∃ t ∈ G n, R n w = (t : WithTop NNReal) ∧ w ∈ A t} := by
      ext w
      constructor
      · rintro ⟨hf,ha⟩
        obtain ⟨t,ht,ht',_⟩ := hAtt n w hf
        rw [ht',WithTop.untopD_coe] at ha
        exact ⟨t,ht,ht',ha⟩
      · rintro ⟨t,_,ht,ha⟩
        refine ⟨by rw [ht]; exact WithTop.coe_ne_top,?_⟩
        rw [ht,WithTop.untopD_coe]
        exact ha
    rw [he]
    exact (hStop n).2.2.2
  filter_upwards [hApprox] with w hw
  have hl (n : Nat) : T w ≤ R n w := by
    by_cases hn : R n w = ⊤
    · rw [hn]; exact le_top
    obtain ⟨t,ht,he,he'⟩ := hAtt n w hn
    rw [he]
    exact hw.1 t (hGD n ht) he'
  have he : (⨅ n, R n w) = T w := by
    apply le_antisymm _ (le_iInf hl)
    by_contra! h
    obtain ⟨b,hb,hb'⟩ := exists_between h
    cases b using WithTop.recTopCoe with
    | top => exact (not_lt_of_ge le_top) hb'
    | coe a =>
      obtain ⟨t,ht,hta,hEw⟩ := hw.2 a hb
      obtain ⟨n,hn⟩ := hcover t ht
      have hR : R n w ≤ (t : WithTop NNReal) := (hStop n).2.2.1 w t hn hEw
      exact (not_lt_of_ge ((iInf_le _ n).trans hR)) ((WithTop.coe_lt_coe.mpr hta).trans hb')
  exact ⟨hl,by rw [← he]; exact tendsto_atTop_iInf (hAnti w)⟩
