-- Prove2me | solution 1 for ExPostPrivacy.dp_trim
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:14:34.983743+00:00
-- url     : https://prove2.me/submissions/4c922e9d-f667-400e-ac72-4fbbb4f3f8a5

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting
open MeasureTheory
open scoped ENNReal

section
variable {Y : Type} [MeasurableSpace Y]

private theorem trim_mass (P Q : Measure Y) [IsProbabilityMeasure P] (k δ : ℝ≥0∞)
    (h : ∀ S, MeasurableSet S → P S ≤ k * Q S + δ) :
    1 - δ ≤ (P ⊓ k • Q) Set.univ := by
  rw [Measure.inf_apply MeasurableSet.univ]
  apply le_sInf
  rintro m ⟨T,rfl⟩
  simp only [Set.inter_univ,Measure.smul_apply,smul_eq_mul]
  have hu : 1 ≤ P T + P Tᶜ := by
    simpa only [Set.union_compl_self,measure_univ] using measure_union_le (μ := P) T Tᶜ
  have hv := (measure_mono (μ := P) (subset_toMeasurable Q Tᶜ)).trans
    (h _ (measurableSet_toMeasurable _ _))
  rw [measure_toMeasurable] at hv
  rw [tsub_le_iff_right,add_assoc]
  exact hu.trans (add_le_add_right hv _)

private theorem trim_interpolate (E D : Measure Y) [IsFiniteMeasure D] (m : ℝ≥0∞)
    (h : E ≤ D) (hE : E Set.univ ≤ m) (hD : m ≤ D Set.univ) :
    ∃ N : Measure Y, E ≤ N ∧ N ≤ D ∧ N Set.univ = m := by
  have : IsFiniteMeasure E := isFiniteMeasure_of_le D h
  by_cases he : E Set.univ = m
  · exact ⟨E, le_rfl, h, he⟩
  let d := D Set.univ - E Set.univ
  have hd : d ≠ 0 := (tsub_pos_of_lt ((lt_of_le_of_ne hE he).trans_le hD)).ne'
  have hf : d ≠ ⊤ := ENNReal.sub_ne_top (measure_ne_top _ _)
  let r := (m - E Set.univ) / d
  have hr : r ≤ 1 := by
    rw [show r = (m - E Set.univ) * d⁻¹ by rfl]
    exact (mul_le_mul_left (tsub_le_tsub_right hD _) _).trans_eq (ENNReal.mul_inv_cancel hd hf)
  refine ⟨r • (D - E) + E, Measure.le_add_left le_rfl, ?_, ?_⟩
  · have hl : r • (D - E) ≤ (1 : ℝ≥0∞) • (D - E) := by gcongr
    rw [one_smul] at hl
    exact (add_le_add_left hl E).trans_eq (Measure.sub_add_cancel_of_le h)
  · rw [Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.sub_apply MeasurableSet.univ h]
    exact congrArg (· + E Set.univ) (ENNReal.div_mul_cancel (b := m - E Set.univ) hd hf)
      |>.trans (tsub_add_cancel_of_le hE)

private theorem trim_lower (P Q : Measure Y) {k : ℝ≥0∞} (hk : 1 ≤ k) (hf : k ≠ ⊤) :
    k⁻¹ • (P ⊓ k • Q) ≤ Q ⊓ k • P := by
  have h0 := (zero_lt_one.trans_le hk).ne'
  apply le_inf
  · exact (smul_le_smul_left k⁻¹ inf_le_right).trans_eq
      (by rw [smul_smul,ENNReal.inv_mul_cancel h0 hf,one_smul])
  · apply le_trans (smul_le_smul_left k⁻¹ inf_le_left)
    have ht := (ENNReal.inv_le_one.mpr hk).trans hk
    gcongr

private theorem trim_solve (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {k t : ℝ≥0∞} (hk : 1 ≤ k) (hf : k ≠ ⊤) (ht : 0 < t)
    (hm : t ≤ (P ⊓ k • Q) Set.univ)
    (h : (P ⊓ k • Q) Set.univ ≤ (Q ⊓ k • P) Set.univ) :
    ∃ U V : Measure Y, IsProbabilityMeasure U ∧ IsProbabilityMeasure V ∧
      t • U ≤ P ∧ t • V ≤ Q ∧ U ≤ k • V ∧ V ≤ k • U := by
  let C := P ⊓ k • Q
  let D := Q ⊓ k • P
  let m := C Set.univ
  have hC : C ≤ P := inf_le_left
  have hD : D ≤ Q := inf_le_left
  have : IsFiniteMeasure C := isFiniteMeasure_of_le P hC
  have : IsFiniteMeasure D := isFiniteMeasure_of_le Q hD
  have h0 : m ≠ 0 := (ht.trans_le hm).ne'
  have hmfin : m ≠ ⊤ := measure_ne_top _ _
  have hk0 := (zero_lt_one.trans_le hk).ne'
  have he : k⁻¹ • C ≤ C := by
    simpa using (show k⁻¹ • C ≤ (1 : ℝ≥0∞) • C from
      fun S => mul_le_mul_left (ENNReal.inv_le_one.mpr hk) (C S))
  obtain ⟨N,hN,hN',heq⟩ := trim_interpolate (k⁻¹ • C) D m
    (trim_lower P Q hk hf) (he _) h
  have hCN : C ≤ k • N := by
    have hu := smul_le_smul_left k hN
    rwa [smul_smul,ENNReal.mul_inv_cancel hk0 hf,one_smul] at hu
  have hNC : N ≤ k • C := by
    have hu := smul_le_smul_left k (trim_lower Q P hk hf)
    rw [smul_smul,ENNReal.mul_inv_cancel hk0 hf,one_smul] at hu
    exact hN'.trans hu
  have hn (M : Measure Y) (hM : M Set.univ = m) : IsProbabilityMeasure (m⁻¹ • M) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul,hM,ENNReal.inv_mul_cancel h0 hmfin]⟩
  have hl (M : Measure Y) : t • (m⁻¹ • M) ≤ M := by
    have hr : t • (m⁻¹ • M) ≤ m • (m⁻¹ • M) := by gcongr
    rwa [smul_smul m,ENNReal.mul_inv_cancel h0 hmfin,one_smul] at hr
  refine ⟨m⁻¹ • C,m⁻¹ • N,hn _ rfl,hn _ heq,(hl _).trans hC,(hl _).trans (hN'.trans hD),?_,?_⟩
  · rw [smul_comm k]
    exact smul_le_smul_left _ hCN
  · rw [smul_comm k]
    exact smul_le_smul_left _ hNC

end

theorem solution {Y : Type} [MeasurableSpace Y] (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ε δ : ℝ) (he : 0 ≤ ε) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hpq : ∀ S, MeasurableSet S → P S ≤ ENNReal.ofReal (Real.exp ε) * Q S + ENNReal.ofReal δ)
    (hqp : ∀ S, MeasurableSet S → Q S ≤ ENNReal.ofReal (Real.exp ε) * P S + ENNReal.ofReal δ) :
    ∃ U V : Measure Y, IsProbabilityMeasure U ∧ IsProbabilityMeasure V ∧
      ENNReal.ofReal (1-δ) • U ≤ P ∧ ENNReal.ofReal (1-δ) • V ≤ Q ∧
      U ≤ ENNReal.ofReal (Real.exp ε) • V ∧ V ≤ ENNReal.ofReal (Real.exp ε) • U := by
  let k := ENNReal.ofReal (Real.exp ε)
  let t := ENNReal.ofReal (1-δ)
  have hk : 1 ≤ k := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr he))
  by_cases h : δ = 1
  · have hP : P ≤ k • P := by
      simpa using (show (1 : ℝ≥0∞) • P ≤ k • P from fun S => mul_le_mul_left hk (P S))
    exact ⟨P,P,inferInstance,inferInstance,by simp [h]; exact bot_le,by simp [h]; exact bot_le,hP,hP⟩
  have ht : 0 < t := ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_of_le_of_ne hd' h))
  have h1 : t ≤ (P ⊓ k • Q) Set.univ := by
    rw [show t = 1 - ENNReal.ofReal δ by simp [t,ENNReal.ofReal_sub _ hd]]
    exact trim_mass P Q _ _ hpq
  have h2 : t ≤ (Q ⊓ k • P) Set.univ := by
    rw [show t = 1 - ENNReal.ofReal δ by simp [t,ENNReal.ofReal_sub _ hd]]
    exact trim_mass Q P _ _ hqp
  rcases le_total ((P ⊓ k • Q) Set.univ) ((Q ⊓ k • P) Set.univ) with hu|hu
  · exact trim_solve P Q hk ENNReal.ofReal_ne_top ht h1 hu
  obtain ⟨V,U,hV,hU,hV',hU',hv,hu⟩ := trim_solve Q P hk ENNReal.ofReal_ne_top ht h2 hu
  exact ⟨U,V,hU,hV,hU',hV',hu,hv⟩
