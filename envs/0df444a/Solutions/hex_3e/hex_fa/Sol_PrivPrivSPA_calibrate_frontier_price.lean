-- Prove2me | solution 1 for PrivPrivSPA.calibrate_frontier_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:09:04.494398+00:00
-- url     : https://prove2.me/submissions/4dea9c25-1e21-418a-8fd1-1528a610f6fa

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}
private lemma uniform_prob {a b : ℝ} (hab : a < b) : IsProbabilityMeasure (uniformIoo a b) := by
  constructor
  simp [uniformIoo,Real.volume_Ioo,ENNReal.inv_mul_cancel,ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)]
private lemma sec_shift (hN : 2 ≤ N) (a : ℝ) (s : Fin N → ℝ) :
    secmax (fun i => a + s i) = a + secmax s := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  have rem (k : Fin N) : (⨆ j : {j : Fin N // j ≠ k}, a + s j) = a + ⨆ j : {j : Fin N // j ≠ k}, s j := by
    obtain ⟨j,hj⟩ := exists_ne k
    let : Nonempty {j : Fin N // j ≠ k} := ⟨⟨j,hj⟩⟩
    exact ((OrderIso.addLeft a).map_ciSup (Finite.bddAbove_range (fun j : {j : Fin N // j ≠ k} => s j))).symm
  simp only [secmax,rem]
  exact ((OrderIso.addLeft a).map_ciInf (Finite.bddBelow_range _)).symm

private lemma price_member (hN : 2 ≤ N) (s : Fin N → ℝ) : ∃ j, s j = secmax s := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin N => ⨆ j : {j : Fin N // j ≠ i}, s j)
  obtain ⟨k,hk⟩ := exists_ne i
  let : Nonempty {j : Fin N // j ≠ i} := ⟨⟨k,hk⟩⟩
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ i} => s j)
  exact ⟨j,hj.trans hi⟩

private lemma shift_uniform (a L : ℝ) :
    (uniformIoo 0 L).map (fun t => a+t) = uniformIoo a (a+L) := by
  have hpre : (fun t : ℝ => a+t) ⁻¹' Set.Ioo a (a+L) = Set.Ioo 0 L := by ext t; simp
  have h := measurePreserving_add_left (volume : Measure ℝ) a
  simp only [uniformIoo,sub_zero,add_sub_cancel_left,Measure.map_smul,← hpre,
    ← Measure.restrict_map h.measurable measurableSet_Ioo,h.map_eq]

theorem solution {N : ℕ} (hN : 2 ≤ N) (k : Fin N) (lo R hi p : ℝ)
    (hl : lo < R) (hh : R < hi) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ a b : ℝ, lo < a ∧ a < b ∧ b < hi ∧
      let μ := Measure.pi (fun _ : Fin N => uniformIoo a b)
      (1-p) * (∫ s, secmax s ∂μ) + p * (∫ s, ⨆ j : {j : Fin N // j ≠ k}, s j ∂μ) = R := by
  classical
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨l,hlk⟩ := exists_ne k
  let : Nonempty {j : Fin N // j ≠ k} := ⟨⟨l,hlk⟩⟩
  let L := min ((R-lo)/2) ((hi-R)/2)
  have hL : 0 < L := lt_min (by linarith) (by linarith)
  have hLl : L ≤ (R-lo)/2 := min_le_left _ _
  have hLh : L ≤ (hi-R)/2 := min_le_right _ _
  let ν := uniformIoo 0 L
  let μ := Measure.pi (fun _ : Fin N => ν)
  let : IsProbabilityMeasure ν := uniform_prob hL
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let g (s : Fin N → ℝ) := ⨆ j : {j : Fin N // j ≠ k}, s j
  have hbox : ∀ᵐ s ∂μ, ∀ i, s i ∈ Set.Ioo 0 L := ae_all_iff.mpr fun i =>
    Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => ν) (i := i)
      (Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _)
  have hsec : ∀ᵐ s ∂μ, secmax s ∈ Set.Icc (0:ℝ) L := by
    filter_upwards [hbox] with s hs
    obtain ⟨j,hj⟩ := price_member hN s
    rw [← hj]; exact ⟨(hs j).1.le,(hs j).2.le⟩
  have hother : ∀ᵐ s ∂μ, g s ∈ Set.Icc (0:ℝ) L := by
    filter_upwards [hbox] with s hs
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ k} => s j)
    exact ⟨(hs j).1.le.trans_eq hj,hj.ge.trans (hs j).2.le⟩
  have hsm : Measurable (@secmax N) := Measurable.iInf fun i => Measurable.iSup fun j => measurable_pi_apply (j : Fin N)
  have hgm : Measurable g := Measurable.iSup fun j => measurable_pi_apply (j : Fin N)
  have facts (f : (Fin N → ℝ) → ℝ) (hf : Measurable f) (h : ∀ᵐ s ∂μ, f s ∈ Set.Icc (0:ℝ) L) :
      Integrable f μ ∧ (∫ s, f s ∂μ) ∈ Set.Icc (0:ℝ) L := by
    have hi : Integrable f μ := (integrable_const L).mono' hf.aestronglyMeasurable (h.mono fun _ H => (Real.norm_of_nonneg H.1).trans_le H.2)
    exact ⟨hi,integral_nonneg_of_ae (h.mono fun _ H => H.1),by simpa using integral_mono_ae hi (integrable_const L) (h.mono fun _ H => H.2)⟩
  obtain ⟨hsi,hs0,hsL⟩ := facts secmax hsm hsec
  obtain ⟨hgi,hg0,hgL⟩ := facts g hgm hother
  let r := (1-p)*(∫ s, secmax s ∂μ) + p*(∫ s, g s ∂μ)
  have hr0 : 0 ≤ r := add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hs0) (mul_nonneg hp0 hg0)
  have hrL : r ≤ L := by
    calc
      _ ≤ (1-p)*L + p*L := add_le_add (mul_le_mul_of_nonneg_left hsL (sub_nonneg.mpr hp1)) (mul_le_mul_of_nonneg_left hgL hp0)
      _ = L := by ring
  let a := R-r
  have hmap : μ.map (fun s j => a+s j) = Measure.pi (fun _ : Fin N => uniformIoo a (a+L)) := by
    change (Measure.pi _).map _ = _
    rw [Measure.pi_map_pi (f := fun (_ : Fin N) (t : ℝ) => a+t) (fun _ => (measurable_const.add measurable_id).aemeasurable)]
    simp only [ν,shift_uniform]
  have hT : Measurable (fun s : Fin N → ℝ => fun j => a+s j) := measurable_pi_lambda _ fun j => measurable_const.add (measurable_pi_apply j)
  have hgshift (s : Fin N → ℝ) : g (fun j => a+s j) = a+g s :=
    ((OrderIso.addLeft a).map_ciSup (Finite.bddAbove_range (fun j : {j : Fin N // j ≠ k} => s j))).symm
  refine ⟨a,a+L,by dsimp [a]; linarith,by linarith,by dsimp [a]; linarith,?_⟩
  change (1-p)*(∫ s, secmax s ∂Measure.pi _) + p*(∫ s, g s ∂Measure.pi _) = R
  rw [← hmap,integral_map hT.aemeasurable hsm.aestronglyMeasurable,integral_map hT.aemeasurable hgm.aestronglyMeasurable]
  simp only [sec_shift hN,hgshift,integral_add (integrable_const a) hgi,integral_add (integrable_const a) hsi,integral_const,probReal_univ,one_smul]
  dsimp [a,r]
  ring
