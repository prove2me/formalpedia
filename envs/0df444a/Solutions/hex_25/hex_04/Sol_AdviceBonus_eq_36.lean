-- Prove2me | solution 1 for AdviceBonus.eq_36
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T21:18:24.09088+00:00
-- url     : https://prove2.me/submissions/e92942a4-1f07-45cf-8aac-021c9dd41970

import Mathlib
import Definitions.hex_7b.hex_f3.Def_AdviceBonus_Model
import Theorems.hex_ee.hex_dc.Thm_AdviceBonus_lemma_5

open AdviceBonus

private lemma clamp01_of_mem_Icc {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_right h.2, max_eq_right h.1]

private lemma clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clamp01
  exact ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 t)⟩

private lemma G_hasDerivWithinAt (D : Dist) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt D.G (D.g q) (Set.Icc 0 1) q := by
  let gExt : ℝ → ℝ := fun x => D.g (clamp01 x)
  have hgExt_cont : Continuous gExt :=
    D.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      clamp01_mem_Icc
  have hd : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, gExt t) (gExt q) q :=
    intervalIntegral.integral_hasDerivAt_right
      (hgExt_cont.intervalIntegrable 0 q)
      (hgExt_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds q))
      hgExt_cont.continuousAt
  have hwd : HasDerivWithinAt (fun x => ∫ t in (0 : ℝ)..x, gExt t) (D.g q) (Set.Icc 0 1) q := by
    have hq_eq : gExt q = D.g q := by simp [gExt, clamp01_of_mem_Icc hq]
    rw [← hq_eq]
    exact hd.hasDerivWithinAt
  have heq : ∀ x ∈ Set.Icc (0 : ℝ) 1, D.G x = ∫ t in (0 : ℝ)..x, gExt t := by
    intro x hx
    unfold Dist.G cdf
    apply intervalIntegral.integral_congr
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx ht
    simp [gExt, clamp01_of_mem_Icc ht_icc]
  exact hwd.congr heq (heq q hq)

private lemma G_hasDerivAt (D : Dist) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt D.G (D.g q) q :=
  (G_hasDerivWithinAt D ⟨hq.1.le, hq.2.le⟩).hasDerivAt (Icc_mem_nhds hq.1 hq.2)

private lemma G_continuousOn (D : Dist) : ContinuousOn D.G (Set.Icc 0 1) :=
  fun _ hq => (G_hasDerivWithinAt D hq).continuousWithinAt

private lemma integral_G_hasDerivAt (D : Dist) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, D.G t) (D.G q) q := by
  let GExt : ℝ → ℝ := fun x => D.G (clamp01 x)
  have hGExt_cont : Continuous GExt :=
    (G_continuousOn D).comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      clamp01_mem_Icc
  have hd : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, GExt t) (GExt q) q :=
    intervalIntegral.integral_hasDerivAt_right
      (hGExt_cont.intervalIntegrable 0 q)
      (hGExt_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds q))
      hGExt_cont.continuousAt
  have hq_eq : GExt q = D.G q := by simp [GExt, clamp01_of_mem_Icc ⟨hq.1.le, hq.2.le⟩]
  rw [hq_eq] at hd
  have hev : (fun x => ∫ t in (0 : ℝ)..x, D.G t) =ᶠ[nhds q]
      (fun x => ∫ t in (0 : ℝ)..x, GExt t) := by
    filter_upwards [Icc_mem_nhds hq.1 hq.2] with x hx
    apply intervalIntegral.integral_congr
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx ht
    simp [GExt, clamp01_of_mem_Icc ht_icc]
  exact hd.congr_of_eventuallyEq hev

private lemma G_half (D : Dist) : D.G (1 / 2) = 1 / 2 := by
  have h := D.symm (1 / 2) (by norm_num)
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1] at h
  change cdf D.g (1 / 2) = 1 / 2
  linarith

private lemma g_symm (D : Dist) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    D.g (1 - q) = D.g q := by
  have h1q : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hd1 : HasDerivAt D.G (D.g q) q := G_hasDerivAt D hq
  have hd2 : HasDerivAt (fun x => 1 - D.G (1 - x)) (D.g (1 - q)) q := by
    have hcomp : HasDerivAt (fun x => D.G (1 - x)) (D.g (1 - q) * (-1)) q :=
      (G_hasDerivAt D h1q).comp q ((hasDerivAt_id q).const_sub 1)
    exact (hcomp.const_sub 1).congr_deriv (by ring)
  have heq : D.G =ᶠ[nhds q] fun x => 1 - D.G (1 - x) := by
    filter_upwards [Icc_mem_nhds hq.1 hq.2] with x hx
    exact D.symm x hx
  exact (hd2.congr_of_eventuallyEq heq).unique hd1

private lemma integral_G_symm_interval (D : Dist) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ q in a..(1 - a), D.G q = 1 / 2 - a := by
  have h1a : 1 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hcont := G_continuousOn D
  have hsub : Set.uIcc a (1 - a) ⊆ Set.Icc 0 1 := Set.uIcc_subset_Icc ha h1a
  have hi1 : IntervalIntegrable D.G MeasureTheory.volume a (1 - a) :=
    (hcont.mono hsub).intervalIntegrable
  have hi2 : IntervalIntegrable (fun q => D.G (1 - q)) MeasureTheory.volume a (1 - a) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact hcont.comp (continuousOn_const.sub continuousOn_id)
      (fun q hq => ⟨by linarith [(hsub hq).2], by linarith [(hsub hq).1]⟩)
  have hsym : ∫ q in a..(1 - a), D.G (1 - q) = ∫ q in a..(1 - a), D.G q := by
    have h := intervalIntegral.integral_comp_sub_left (fun x => D.G x) (1 : ℝ) (a := a) (b := 1 - a)
    have h1 : (1 : ℝ) - (1 - a) = a := by ring
    rw [h1] at h
    exact h
  have hsum : (∫ q in a..(1 - a), D.G q) + (∫ q in a..(1 - a), D.G (1 - q)) =
      ∫ _ in a..(1 - a), (1 : ℝ) := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    apply intervalIntegral.integral_congr
    intro q hq
    have h := D.symm q (hsub hq)
    change D.G q + D.G (1 - q) = 1
    change cdf D.g q = 1 - cdf D.g (1 - q) at h
    unfold Dist.G
    linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hsum
  linarith

private lemma deriv_probs_along_curve (D : Dist) (w : ℝ) (hw : 0 < w)
    (sA sB : ℝ → ℝ × ℝ) (t₀ a u' v' : ℝ)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hu_eq : ∀ t, 1 / 2 - ((sA t).1 - (sB t).1 + (sA t).2) / (2 * w) =
      a + u' * (t - t₀))
    (hv_eq : ∀ t, 1 / 2 - ((sA t).1 - (sB t).1 - (sB t).2) / (2 * w) =
      (1 - a) + v' * (t - t₀)) :
    HasDerivAt (fun t => pr1 D w (sA t) (sB t))
      (D.g a * (u' - v') / 2) t₀ ∧
    HasDerivAt (fun t => prA2 D w (sA t) (sB t))
      (-(D.g (1 / 2) * (1 - D.G a) ^ 2 * (u' + v') + D.g a * u' / 2)) t₀ ∧
    HasDerivAt (fun t => prB2 D w (sA t) (sB t))
      (D.g (1 / 2) * (1 - D.G a) ^ 2 * (u' + v') + D.g a * v' / 2) t₀ := by
  let u : ℝ → ℝ := fun t => a + u' * (t - t₀)
  let v : ℝ → ℝ := fun t => (1 - a) + v' * (t - t₀)
  have hu_t0 : u t₀ = a := by simp [u]
  have hv_t0 : v t₀ = 1 - a := by simp [v]
  have h1a : 1 - a ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hdu : HasDerivAt u u' t₀ :=
    ((((hasDerivAt_id t₀).sub_const t₀).const_mul u').const_add a).congr_deriv (by ring)
  have hdv : HasDerivAt v v' t₀ :=
    ((((hasDerivAt_id t₀).sub_const t₀).const_mul v').const_add (1 - a)).congr_deriv (by ring)
  have hu_ioo : ∀ᶠ t in nhds t₀, u t ∈ Set.Ioo (0 : ℝ) 1 :=
    hdu.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rwa [hu_t0]))
  have hv_ioo : ∀ᶠ t in nhds t₀, v t ∈ Set.Ioo (0 : ℝ) 1 :=
    hdv.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rwa [hv_t0]))
  have hq2A_ev : (fun t => q2A w (sA t) (sB t)) =ᶠ[nhds t₀] u := by
    filter_upwards [hu_ioo] with t ht
    unfold q2A
    rw [hu_eq t, clamp01_of_mem_Icc ⟨ht.1.le, ht.2.le⟩]
  have hq2B_ev : (fun t => q2B w (sA t) (sB t)) =ᶠ[nhds t₀] v := by
    filter_upwards [hv_ioo] with t ht
    unfold q2B
    rw [hv_eq t, clamp01_of_mem_Icc ⟨ht.1.le, ht.2.le⟩]
  have hq2A_deriv : HasDerivAt (fun t => q2A w (sA t) (sB t)) u' t₀ :=
    hdu.congr_of_eventuallyEq hq2A_ev
  have hq2B_deriv : HasDerivAt (fun t => q2B w (sA t) (sB t)) v' t₀ :=
    hdv.congr_of_eventuallyEq hq2B_ev
  have hq2A_t0 : q2A w (sA t₀) (sB t₀) = a := by
    rw [hq2A_ev.eq_of_nhds, hu_t0]
  have hq2B_t0 : q2B w (sA t₀) (sB t₀) = 1 - a := by
    rw [hq2B_ev.eq_of_nhds, hv_t0]
  let q1loc : ℝ → ℝ := fun t => u t + (∫ q in (0 : ℝ)..v t, D.G q) - (∫ q in (0 : ℝ)..u t, D.G q)
  have hq1_ev : (fun t => q1 D w (sA t) (sB t)) =ᶠ[nhds t₀] q1loc := by
    filter_upwards [hu_ioo, hv_ioo, hq2A_ev, hq2B_ev] with t htu htv hqA hqB
    have hA_ioo : q2A w (sA t) (sB t) ∈ Set.Ioo (0 : ℝ) 1 := by rwa [hqA]
    have hB_ioo : q2B w (sA t) (sB t) ∈ Set.Ioo (0 : ℝ) 1 := by rwa [hqB]
    rw [AdviceBonus.lemma_5 D w hw (sA t) (sB t) hA_ioo hB_ioo, hqA, hqB]
    have hiG : ∀ x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        IntervalIntegrable D.G MeasureTheory.volume x y := fun x y hx hy =>
      ((G_continuousOn D).mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hiG 0 (u t) ⟨le_rfl, zero_le_one⟩ ⟨htu.1.le, htu.2.le⟩)
      (hiG (u t) (v t) ⟨htu.1.le, htu.2.le⟩ ⟨htv.1.le, htv.2.le⟩)
    dsimp only [q1loc]
    linarith
  have hG1a : D.G (1 - a) = 1 - D.G a := by
    have h := D.symm a ⟨ha.1.le, ha.2.le⟩
    change cdf D.g a = 1 - cdf D.g (1 - a) at h
    unfold Dist.G
    linarith
  have hq1_t0 : q1 D w (sA t₀) (sB t₀) = 1 / 2 := by
    have hA_ioo : q2A w (sA t₀) (sB t₀) ∈ Set.Ioo (0 : ℝ) 1 := by rwa [hq2A_t0]
    have hB_ioo : q2B w (sA t₀) (sB t₀) ∈ Set.Ioo (0 : ℝ) 1 := by rwa [hq2B_t0]
    rw [AdviceBonus.lemma_5 D w hw (sA t₀) (sB t₀) hA_ioo hB_ioo, hq2A_t0, hq2B_t0,
      integral_G_symm_interval D ⟨ha.1.le, ha.2.le⟩]
    ring
  have hq1_deriv : HasDerivAt (fun t => q1 D w (sA t) (sB t)) ((1 - D.G a) * (u' + v')) t₀ := by
    have h1 : HasDerivAt (fun t => ∫ q in (0 : ℝ)..v t, D.G q) (D.G (1 - a) * v') t₀ := by
      have hv_mem : v t₀ ∈ Set.Ioo (0 : ℝ) 1 := by rwa [hv_t0]
      have hcomp := (integral_G_hasDerivAt D hv_mem).comp t₀ hdv
      rw [hv_t0] at hcomp
      exact hcomp
    have h2 : HasDerivAt (fun t => ∫ q in (0 : ℝ)..u t, D.G q) (D.G a * u') t₀ := by
      have hu_mem : u t₀ ∈ Set.Ioo (0 : ℝ) 1 := by rwa [hu_t0]
      have hcomp := (integral_G_hasDerivAt D hu_mem).comp t₀ hdu
      rw [hu_t0] at hcomp
      exact hcomp
    have hloc : HasDerivAt q1loc (u' + D.G (1 - a) * v' - D.G a * u') t₀ :=
      (hdu.add h1).sub h2
    exact (hloc.congr_deriv (by rw [hG1a]; ring)).congr_of_eventuallyEq hq1_ev
  have hGq1 : HasDerivAt (fun t => D.G (q1 D w (sA t) (sB t)))
      (D.g (1 / 2) * ((1 - D.G a) * (u' + v'))) t₀ := by
    have hq1_mem : q1 D w (sA t₀) (sB t₀) ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [hq1_t0]; norm_num
    have h := (G_hasDerivAt D hq1_mem).comp t₀ hq1_deriv
    rw [hq1_t0] at h
    exact h
  have hGq2A : HasDerivAt (fun t => D.G (q2A w (sA t) (sB t))) (D.g a * u') t₀ := by
    have hqA_mem : q2A w (sA t₀) (sB t₀) ∈ Set.Ioo (0 : ℝ) 1 := by rwa [hq2A_t0]
    have h := (G_hasDerivAt D hqA_mem).comp t₀ hq2A_deriv
    rw [hq2A_t0] at h
    exact h
  have hGq2B : HasDerivAt (fun t => D.G (q2B w (sA t) (sB t))) (D.g a * v') t₀ := by
    have hqB_mem : q2B w (sA t₀) (sB t₀) ∈ Set.Ioo (0 : ℝ) 1 := by rwa [hq2B_t0]
    have h := (G_hasDerivAt D hqB_mem).comp t₀ hq2B_deriv
    rw [hq2B_t0, g_symm D ha] at h
    exact h
  have hGq1_val : D.G (q1 D w (sA t₀) (sB t₀)) = 1 / 2 := by rw [hq1_t0, G_half]
  have hGq2A_val : D.G (q2A w (sA t₀) (sB t₀)) = D.G a := by rw [hq2A_t0]
  have hGq2B_val : D.G (q2B w (sA t₀) (sB t₀)) = 1 - D.G a := by rw [hq2B_t0, hG1a]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hGq1.mul (hGq2B.const_sub 1)
    have h2 := (hGq1.const_sub 1).mul hGq2A
    exact (h1.add h2).congr_deriv (by rw [hGq1_val, hGq2A_val, hGq2B_val]; ring)
  · have h := (hGq1.const_sub 1).mul (hGq2A.const_sub 1)
    exact h.congr_deriv (by rw [hGq1_val, hGq2A_val]; ring)
  · have h := hGq1.mul hGq2B
    exact h.congr_deriv (by rw [hGq1_val, hGq2B_val]; ring)

theorem solution (D : Dist) (w : ℝ) (hw : 0 < w) (f b : ℝ) (hb : 0 < b) (hbw : b < w) :
    let a := q2A w (f, b) (f, b)
    let dPr2f := (4 * D.g (1 / 2) * (1 - D.G a) ^ 2 + D.g a) / (4 * w)
    let dPr2b := (2 * D.g (1 / 2) * (1 - D.G a) ^ 2 + D.g a) / (4 * w)
    HasDerivAt (fun x => pr1 D w (x, b) (f, b)) 0 f ∧
    HasDerivAt (fun y => pr1 D w (f, y) (f, b)) (-(D.g a / (4 * w))) b ∧
    HasDerivAt (fun x => prA2 D w (x, b) (f, b)) dPr2f f ∧
    HasDerivAt (fun y => prA2 D w (f, y) (f, b)) dPr2b b ∧
    HasDerivAt (fun x => pr1 D w (f, b) (x, b)) 0 f ∧
    HasDerivAt (fun y => pr1 D w (f, b) (f, y)) (-(D.g a / (4 * w))) b ∧
    HasDerivAt (fun x => prB2 D w (f, b) (x, b)) dPr2f f ∧
    HasDerivAt (fun y => prB2 D w (f, b) (f, y)) dPr2b b ∧
    2 * dPr2b - dPr2f = D.g a / (4 * w) := by
  dsimp only
  have ha_val : q2A w (f, b) (f, b) = 1 / 2 - b / (2 * w) := by
    unfold q2A
    have hmem : 1 / 2 - (f - f + b) / (2 * w) ∈ Set.Icc (0 : ℝ) 1 := by
      have hpos : 0 < b / (2 * w) := div_pos hb (by linarith)
      have hlt : b / (2 * w) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      constructor <;> simp only [sub_self, zero_add] <;> linarith
    rw [clamp01_of_mem_Icc hmem]
    ring
  have ha_ioo : q2A w (f, b) (f, b) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ha_val]
    have hpos : 0 < b / (2 * w) := div_pos hb (by linarith)
    have hlt : b / (2 * w) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact ⟨by linarith, by linarith⟩
  have hw0 : w ≠ 0 := hw.ne'
  set a := q2A w (f, b) (f, b)
  have h1 := deriv_probs_along_curve D w hw (fun x => (x, b)) (fun _ => (f, b)) f a
    (-(1 / (2 * w))) (-(1 / (2 * w))) ha_ioo
    (fun x => by rw [ha_val]; field_simp; ring)
    (fun x => by rw [ha_val]; field_simp; ring)
  have h2 := deriv_probs_along_curve D w hw (fun y => (f, y)) (fun _ => (f, b)) b a
    (-(1 / (2 * w))) 0 ha_ioo
    (fun y => by rw [ha_val]; field_simp; ring)
    (fun y => by rw [ha_val]; field_simp; ring)
  have h3 := deriv_probs_along_curve D w hw (fun _ => (f, b)) (fun x => (x, b)) f a
    (1 / (2 * w)) (1 / (2 * w)) ha_ioo
    (fun x => by rw [ha_val]; field_simp; ring)
    (fun x => by rw [ha_val]; field_simp; ring)
  have h4 := deriv_probs_along_curve D w hw (fun _ => (f, b)) (fun y => (f, y)) b a
    0 (1 / (2 * w)) ha_ioo
    (fun y => by rw [ha_val]; field_simp; ring)
    (fun y => by rw [ha_val]; field_simp; ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h1.1.congr_deriv (by ring)
  · exact h2.1.congr_deriv (by field_simp; ring)
  · exact h1.2.1.congr_deriv (by field_simp; ring)
  · exact h2.2.1.congr_deriv (by field_simp; ring)
  · exact h3.1.congr_deriv (by ring)
  · exact h4.1.congr_deriv (by field_simp; ring)
  · exact h3.2.2.congr_deriv (by field_simp; ring)
  · exact h4.2.2.congr_deriv (by field_simp; ring)
  · field_simp; ring
