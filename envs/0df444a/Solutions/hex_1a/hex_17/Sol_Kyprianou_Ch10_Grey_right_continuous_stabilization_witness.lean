-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.right_continuous_stabilization_witness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:18:35.178656+00:00
-- url     : https://prove2.me/submissions/766a15ee-49f0-4aec-a1c7-5bda993f278e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Time → Ω → Mass) (hZ : ∀ t, Measurable (Z t))
    (hMono : ∀ s t : Time, s ≤ t → ∀ᵐ w ∂P, Z s w ≤ Z t w)
    (hRC : ∀ᵐ w ∂P, ∀ t : Time, Tendsto (fun s : Time => Z s w)
      (nhdsWithin t (Ici t)) (nhds (Z t w)))
    (hPF : ∀ n : ℕ, ∀ᵐ w ∂P, 0 < Z n w ∧ Z n w < ⊤)
    (hInt : ∀ᵐ w ∂P, ∃ n : ℕ, ∀ k ≥ n, Z k w = Z n w) :
    ∃ (amp stop : Ω → Mass), Measurable amp ∧ Measurable stop ∧
      P {w | 0 < amp w ∧ amp w < ⊤ ∧ stop w < ⊤ ∧
        ∀ t : Time, stop w ≤ (t : Mass) → Z t w = amp w} = 1 := by
  classical
  let D := fun j : ℕ × ℕ => (j.1 : Time) / (2 : Time)^j.2
  have hD (n : ℕ) : D (n,0) = (n : Time) := by simp [D]
  have hDm : ∀ᵐ w ∂P, ∀ i j : ℕ × ℕ, D i ≤ D j → Z (D i) w ≤ Z (D j) w := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : D i ≤ D j
    · exact (hMono _ _ h).mono fun _ H _ => H
    · exact Eventually.of_forall fun _ H => False.elim (h H)
  let B := fun (w : Ω) (n : ℕ) => ∀ k : ℕ, n ≤ k → Z k w = Z n w
  have hBm (n : ℕ) : MeasurableSet {w | B w n} := by
    have he : {w | B w n} = ⋂ k : ℕ, {w | n ≤ k → Z k w = Z n w} := by ext w; simp [B]
    rw [he]
    apply MeasurableSet.iInter
    intro k
    by_cases h : n ≤ k
    · simpa [h] using measurableSet_eq_fun (hZ (k : Time)) (hZ (n : Time))
    · simp [h]
  let good := {w | ∃ n : ℕ, B w n}
  have hGood : MeasurableSet good := by
    have he : good = ⋃ n : ℕ, {w | B w n} := by ext w; simp [good]
    rw [he]
    exact MeasurableSet.iUnion hBm
  let W := fun (w : Ω) (n : ℕ) => B w n ∨ w ∉ good
  have hW (w : Ω) : ∃ n, W w n := by
    by_cases h : w ∈ good
    · obtain ⟨n,hn⟩ := h
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr h⟩
  let N := fun w => Nat.find (hW w)
  have hN : Measurable N := measurable_find hW fun n => (hBm n).union hGood.compl
  let amp : Ω → Mass := fun w => Z (N w : Time) w
  let stop : Ω → Mass := fun w => (N w : Mass)
  have hAmp : Measurable amp := by
    intro A hA
    have he : amp ⁻¹' A = ⋃ n : ℕ, (N ⁻¹' {n}) ∩ (Z (n : Time) ⁻¹' A) := by
      ext w
      simp only [amp,mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
      constructor
      · exact fun h => ⟨N w,rfl,h⟩
      · rintro ⟨n,hn,h⟩
        simpa only [hn] using h
    rw [he]
    exact MeasurableSet.iUnion fun n => (hN (measurableSet_singleton n)).inter (hZ _ hA)
  have hStop : Measurable stop := (measurable_of_countable (fun n : ℕ => (n : Mass))).comp hN
  refine ⟨amp,stop,hAmp,hStop,?_⟩
  have hAE : ∀ᵐ w ∂P, w ∈ {w | 0 < amp w ∧ amp w < ⊤ ∧ stop w < ⊤ ∧
        ∀ t : Time, stop w ≤ (t : Mass) → Z t w = amp w} := by
    filter_upwards [hInt,hDm,hRC,ae_all_iff.mpr hPF] with w hI hM hw hfin
    have hG : w ∈ good := hI
    have hB' : B w (N w) := (Nat.find_spec (hW w)).resolve_right (not_not.mpr hG)
    refine ⟨(hfin (N w)).1,(hfin (N w)).2,ENNReal.natCast_lt_top _,?_⟩
    intro t ht
    have htR : (N w : Time) ≤ t := ENNReal.coe_le_coe.mp (by simpa [stop] using ht)
    let d := fun j : ℕ => (Nat.ceil ((t : ℝ)*(2 : ℝ)^j) : Time) / (2 : Time)^j
    have hge (j : ℕ) : t ≤ d j := AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal t j
    have hd : Tendsto d atTop (nhdsWithin t (Ici t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto t,Eventually.of_forall hge⟩
    have hSame (j : ℕ) : Z (d j) w = amp w := by
      let i : ℕ × ℕ := (Nat.ceil ((t : ℝ)*(2 : ℝ)^j),j)
      obtain ⟨k,hk⟩ := exists_nat_gt (d j)
      have hkN : N w ≤ k := by exact_mod_cast (htR.trans ((hge j).trans hk.le))
      have H := hM (N w,0) i (by simpa only [hD] using htR.trans (hge j))
      have K := hM i (k,0) (by simpa only [hD] using hk.le)
      exact le_antisymm (by simpa [D,i,amp,hB' k hkN] using K)
        (by simpa [D,i,amp,hD] using H)
    exact tendsto_nhds_unique ((hw t).comp hd)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (hSame j).symm))
  exact (measure_congr (hAE.mono fun _ h => propext ⟨fun _ => trivial,fun _ => h⟩)).trans measure_univ
