-- Prove2me | Definitions.hex_3e.hex_bf.Def_AutobidSPPE_Lib_DiffA
-- name    : AutobidSPPE_Lib_DiffA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T06:39:27.237226+00:00
-- url     : https://prove2.me/theorems/3ebf4ce8-2695-5728-9171-2d41c3e1d68d
-- title:
--   Autobidding SPPE library: differentiability of endpoint spending
-- statement:
--   Supporting library (Chen–Morgenstern–Yang, Lemma 2.9): the endpoint spending map $y\mapsto(s_i(y))_i$, $s_i(y)=\mathbb E[Z_i(1-Z_i/y_i)_+]$ with $Z_i=\max_{j\ne i}y_jU_j$, is Fréchet differentiable at every profile with all endpoints positive.
--
--   The proof differentiates under the expectation: the integrand is locally Lipschitz in $y$, and for almost every realization of the unit uniforms the highest rival bid has a unique maximizer and differs from $y_i$, so the integrand is locally a smooth function of two coordinates.
-- source:
--   Chen–Morgenstern–Yang, Convergent Dynamics in Second Price Autobidding Games, STOC 2027 submission #758, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/758.pdf, §2 (pp. 7–24)

import Mathlib
import Definitions.hex_9c.hex_60.Def_AutobidSPPE_endpointSpend
section
namespace AutobidSPPE.FDA
open MeasureTheory
theorem valueLaw_one_eq {n : ℕ} :
    valueLaw (fun _ : Fin n => (1 : ℝ)) =
      (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
  have h1 : ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) =
      (volume : Measure ℝ).restrict (Set.Icc 0 1) := by
    simp [ProbabilityTheory.cond, Real.volume_Icc]
  rw [valueLaw, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  simp only [h1]
theorem vol_tie {n : ℕ} (y : Fin n → ℝ) (j l : Fin n) (hjl : j ≠ l) (hyj : y j ≠ 0) :
    ∀ᵐ u ∂(volume : Measure (Fin n → ℝ)), y j * u j ≠ y l * u l := by
  rw [ae_iff]
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := y j • LinearMap.proj j - y l • LinearMap.proj l
  have hsub : {u : Fin n → ℝ | ¬ y j * u j ≠ y l * u l} ⊆ (LinearMap.ker L : Set (Fin n → ℝ)) := by
    intro u hu
    simp only [ne_eq, not_not, Set.mem_setOf_eq] at hu
    simp [L, hu]
  refine measure_mono_null hsub (Measure.addHaar_submodule _ _ ?_)
  intro htop
  have : Pi.single j (1 : ℝ) ∈ LinearMap.ker L := by rw [htop]; trivial
  simp [L, Pi.single_apply, hjl.symm, hyj] at this
theorem vol_hit {n : ℕ} (y : Fin n → ℝ) (j : Fin n) (hyj : y j ≠ 0) (c : ℝ) :
    ∀ᵐ u ∂(volume : Measure (Fin n → ℝ)), y j * u j ≠ c := by
  rw [ae_iff]
  have hsub : {u : Fin n → ℝ | ¬ y j * u j ≠ c} ⊆ {u | u j = c / y j} := by
    intro u hu
    simp only [ne_eq, not_not, Set.mem_setOf_eq] at hu ⊢
    rw [← hu]; field_simp
  refine measure_mono_null hsub ?_
  rw [MeasureTheory.volume_pi]
  exact Measure.pi_hyperplane _ j _
theorem ae_good {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 < y j) :
    ∀ᵐ u ∂(valueLaw (fun _ : Fin n => (1 : ℝ))),
      (∀ j, 0 ≤ u j ∧ u j ≤ 1) ∧ (∀ j l, j ≠ l → y j * u j ≠ y l * u l) ∧
      (∀ j l, j ≠ l → y j * u j ≠ y l) := by
  rw [valueLaw_one_eq]
  have hac : (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1)
      ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have h2 : ∀ᵐ u ∂(volume : Measure (Fin n → ℝ)), ∀ j l, j ≠ l → y j * u j ≠ y l * u l := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro l
    by_cases hjl : j = l
    · exact Filter.Eventually.of_forall fun u h => absurd hjl h
    · filter_upwards [vol_tie y j l hjl (hy j).ne'] with u hu _ using hu
  have h3 : ∀ᵐ u ∂(volume : Measure (Fin n → ℝ)), ∀ j l, j ≠ l → y j * u j ≠ y l := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro l
    filter_upwards [vol_hit y j (hy j).ne' (y l)] with u hu _ using hu
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
    hac.ae_le h2, hac.ae_le h3] with u h1 h2 h3
  exact ⟨fun j => h1 j (Set.mem_univ _), h2, h3⟩
noncomputable def phi (a t : ℝ) : ℝ := t * max (1 - t / a) 0
theorem phi_t (a t t' : ℝ) (ha : 0 < a) (ht : 0 ≤ t) (htt : t ≤ t') :
    |phi a t' - phi a t| ≤ t' - t := by
  unfold phi
  rcases le_or_gt t' a with h1 | h1
  · have e1 : max (1 - t' / a) 0 = 1 - t' / a := max_eq_left (by rw [sub_nonneg, div_le_one ha]; exact h1)
    have e2 : max (1 - t / a) 0 = 1 - t / a := max_eq_left (by rw [sub_nonneg, div_le_one ha]; linarith)
    rw [e1, e2]
    have : t' * (1 - t' / a) - t * (1 - t / a) = (t' - t) * (1 - (t + t') / a) := by
      field_simp; ring
    rw [this, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ t' - t)]
    have h3 : (t + t') / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith
    have h4 : 0 ≤ (t + t') / a := div_nonneg (by linarith) ha.le
    have : |1 - (t + t') / a| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith
  · have e1 : max (1 - t' / a) 0 = 0 := max_eq_right (by rw [sub_nonpos, le_div_iff₀ ha]; linarith)
    rw [e1, mul_zero, zero_sub, abs_neg]
    rcases le_or_gt t a with h2 | h2
    · have e2 : max (1 - t / a) 0 = 1 - t / a := max_eq_left (by rw [sub_nonneg, div_le_one ha]; exact h2)
      rw [e2]
      have hq : 0 ≤ 1 - t / a := by rw [sub_nonneg, div_le_one ha]; exact h2
      rw [abs_of_nonneg (mul_nonneg ht hq)]
      have : t * (1 - t / a) = t * (a - t) / a := by field_simp
      rw [this, div_le_iff₀ ha]
      nlinarith
    · have e2 : max (1 - t / a) 0 = 0 := max_eq_right (by rw [sub_nonpos, le_div_iff₀ ha]; linarith)
      rw [e2]; simp; linarith
theorem phi_a (a a' t : ℝ) (ha : 0 < a) (haa : a ≤ a') (ht : 0 ≤ t) :
    |phi a' t - phi a t| ≤ a' - a := by
  unfold phi
  have ha' : 0 < a' := lt_of_lt_of_le ha haa
  rcases le_or_gt a' t with h1 | h1
  · have e1 : max (1 - t / a') 0 = 0 := max_eq_right (by rw [sub_nonpos, le_div_iff₀ ha']; linarith)
    have e2 : max (1 - t / a) 0 = 0 := max_eq_right (by rw [sub_nonpos, le_div_iff₀ ha]; linarith)
    rw [e1, e2]; simp; linarith
  · have e1 : max (1 - t / a') 0 = 1 - t / a' := max_eq_left (by rw [sub_nonneg, div_le_one ha']; exact h1.le)
    rw [e1]
    rcases le_or_gt a t with h2 | h2
    · have e2 : max (1 - t / a) 0 = 0 := max_eq_right (by rw [sub_nonpos, le_div_iff₀ ha]; linarith)
      rw [e2, mul_zero, sub_zero]
      have hq : 0 ≤ 1 - t / a' := by rw [sub_nonneg, div_le_one ha']; exact h1.le
      rw [abs_of_nonneg (mul_nonneg ht hq)]
      have : t * (1 - t / a') = t * (a' - t) / a' := by field_simp
      rw [this, div_le_iff₀ ha']
      nlinarith
    · have e2 : max (1 - t / a) 0 = 1 - t / a := max_eq_left (by rw [sub_nonneg, div_le_one ha]; exact h2.le)
      rw [e2]
      have : t * (1 - t / a') - t * (1 - t / a) = t ^ 2 * (a' - a) / (a * a') := by
        field_simp; ring
      rw [this, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
        (mul_pos ha ha').le), div_le_iff₀ (mul_pos ha ha')]
      have : t ^ 2 ≤ a * a' := by nlinarith
      nlinarith
theorem phi_lip (a a' t t' : ℝ) (ha : 0 < a) (ha' : 0 < a') (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    |phi a t - phi a' t'| ≤ |t - t'| + |a - a'| := by
  have h1 : |phi a t - phi a t'| ≤ |t - t'| := by
    rcases le_total t t' with h | h
    · rw [abs_sub_comm, abs_of_nonpos (by linarith : t - t' ≤ 0)]; linarith [phi_t a t t' ha ht h]
    · rw [abs_of_nonneg (by linarith : 0 ≤ t - t')]; exact phi_t a t' t ha ht' h
  have h2 : |phi a t' - phi a' t'| ≤ |a - a'| := by
    rcases le_total a a' with h | h
    · rw [abs_sub_comm, abs_of_nonpos (by linarith : a - a' ≤ 0)]; linarith [phi_a a a' t' ha h ht']
    · rw [abs_of_nonneg (by linarith : 0 ≤ a - a')]; exact phi_a a' a t' ha' h ht'
  calc |phi a t - phi a' t'| = |(phi a t - phi a t') + (phi a t' - phi a' t')| := by ring_nf
    _ ≤ |phi a t - phi a t'| + |phi a t' - phi a' t'| := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2
theorem ho_nonneg {n : ℕ} (z u : Fin n → ℝ) (i : Fin n) (hz : ∀ j, 0 ≤ z j) (hu : ∀ j, 0 ≤ u j) :
    0 ≤ highestOther z u i := by
  unfold highestOther
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact le_trans (mul_nonneg (hz j) (hu j)) (Finset.le_sup' (fun j => z j * u j) hj)
  · exact le_rfl
theorem ho_lip {n : ℕ} (z z' u : Fin n → ℝ) (i : Fin n) (hu : ∀ j, |u j| ≤ 1) :
    |highestOther z u i - highestOther z' u i| ≤ ‖z - z'‖ := by
  unfold highestOther
  split_ifs with h
  · have key : ∀ a b : Fin n → ℝ, (Finset.univ.erase i).sup' h (fun j => a j * u j) ≤
        (Finset.univ.erase i).sup' h (fun j => b j * u j) + ‖a - b‖ := by
      intro a b
      apply Finset.sup'_le
      intro j hj
      have h1 : a j * u j - b j * u j ≤ ‖a - b‖ := by
        have : a j * u j - b j * u j = (a - b) j * u j := by simp; ring
        rw [this]
        calc (a - b) j * u j ≤ |(a - b) j * u j| := le_abs_self _
          _ = |(a - b) j| * |u j| := abs_mul _ _
          _ ≤ ‖a - b‖ * 1 := mul_le_mul (norm_le_pi_norm (a - b) j) (hu j) (abs_nonneg _)
              (norm_nonneg _)
          _ = ‖a - b‖ := mul_one _
      have h2 : b j * u j ≤ (Finset.univ.erase i).sup' h (fun j => b j * u j) :=
        Finset.le_sup' (fun j => b j * u j) hj
      linarith
    rw [abs_le]
    constructor
    · have := key z' z; rw [norm_sub_rev] at this; linarith
    · have := key z z'; linarith
  · simp
theorem ho_cont {n : ℕ} (i : Fin n) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => highestOther p.2 p.1 i) := by
  unfold highestOther
  split_ifs with h
  · exact Continuous.finset_sup'_apply h fun j _ =>
      ((continuous_apply j).comp continuous_snd).mul ((continuous_apply j).comp continuous_fst)
  · exact continuous_const
theorem ho_local {n : ℕ} (y u : Fin n → ℝ) (i : Fin n) (h : (Finset.univ.erase i).Nonempty)
    (hd : ∀ j l, j ≠ l → y j * u j ≠ y l * u l) :
    ∃ js : Fin n, js ≠ i ∧ highestOther y u i = y js * u js ∧
      ∀ᶠ z in nhds y, highestOther z u i = z js * u js := by
  obtain ⟨js, hjs, hmax⟩ := Finset.exists_max_image (Finset.univ.erase i) (fun j => y j * u j) h
  have hjsi : js ≠ i := Finset.ne_of_mem_erase hjs
  have hev : ∀ᶠ z in nhds y, ∀ j ∈ (Finset.univ.erase i).erase js, z j * u j < z js * u js := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hlt : y j * u j < y js * u js :=
      lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj)) (hd j js (Finset.ne_of_mem_erase hj))
    exact (((continuous_apply j).mul continuous_const).continuousAt.eventually_lt
      ((continuous_apply js).mul continuous_const).continuousAt hlt)
  have hval : ∀ z : Fin n → ℝ, (∀ j ∈ (Finset.univ.erase i).erase js, z j * u j < z js * u js) →
      highestOther z u i = z js * u js := by
    intro z hz
    unfold highestOther
    rw [dif_pos h]
    apply le_antisymm
    · apply Finset.sup'_le
      intro j hj
      by_cases hjj : j = js
      · rw [hjj]
      · exact (hz j (Finset.mem_erase.2 ⟨hjj, hj⟩)).le
    · exact Finset.le_sup' (fun j => z j * u j) hjs
  refine ⟨js, hjsi, hval y ?_, hev.mono hval⟩
  intro j hj
  exact lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj)) (hd j js (Finset.ne_of_mem_erase hj))
noncomputable def Ft {n : ℕ} (i : Fin n) (c : ℝ) (z u : Fin n → ℝ) : ℝ :=
  phi (max (z i) c) (highestOther z u i)
theorem Ft_cont {n : ℕ} (i : Fin n) (c : ℝ) (hc : 0 < c) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => Ft i c p.2 p.1) := by
  unfold Ft phi
  have h1 := ho_cont (n := n) i
  have h2 : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => max (p.2 i) c) :=
    ((continuous_apply i).comp continuous_snd).max continuous_const
  refine h1.mul ((continuous_const.sub (h1.div h2 fun p => ?_)).max continuous_const)
  exact (lt_of_lt_of_le hc (le_max_right _ _)).ne'
theorem good_diff {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 < y j) (i : Fin n) (c : ℝ) (hc : 0 < c)
    (hci : c < y i) (u : Fin n → ℝ)
    (hd : ∀ j l, j ≠ l → y j * u j ≠ y l * u l) (hh : ∀ j l, j ≠ l → y j * u j ≠ y l) :
    DifferentiableAt ℝ (fun z => Ft i c z u) y := by
  by_cases h : (Finset.univ.erase i).Nonempty
  · obtain ⟨js, hjsi, -, hev⟩ := ho_local y u i h hd
    have hcz : ∀ᶠ z in nhds y, c < z i :=
      continuousAt_const.eventually_lt (continuous_apply i).continuousAt hci
    rcases lt_or_gt_of_ne (hh js i hjsi) with hlt | hgt
    · have hlt' : ∀ᶠ z in nhds y, z js * u js < z i :=
        ((continuous_apply js).mul continuous_const).continuousAt.eventually_lt
          (continuous_apply i).continuousAt hlt
      have hg : DifferentiableAt ℝ (fun z : Fin n → ℝ => (z js * u js) * (1 - (z js * u js) * (z i)⁻¹)) y := by
        have hi : DifferentiableAt ℝ (fun z : Fin n → ℝ => z i) y := (differentiable_apply i).differentiableAt
        have hj : DifferentiableAt ℝ (fun z : Fin n → ℝ => z js * u js) y :=
          ((differentiable_apply js).differentiableAt).mul_const _
        exact hj.mul ((differentiableAt_const _).sub (hj.mul (hi.inv (hy i).ne')))
      refine hg.congr_of_eventuallyEq ?_
      filter_upwards [hev, hcz, hlt'] with z h1 h2 h3
      have hz0 : 0 < z i := lt_trans hc h2
      simp only [Ft, phi, h1, max_eq_left h2.le, div_eq_mul_inv]
      rw [max_eq_left]
      rw [← div_eq_mul_inv, sub_nonneg, div_le_one hz0]; exact h3.le
    · have hgt' : ∀ᶠ z in nhds y, z i < z js * u js :=
        (continuous_apply i).continuousAt.eventually_lt
          ((continuous_apply js).mul continuous_const).continuousAt hgt
      refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hev, hcz, hgt'] with z h1 h2 h3
      have hz0 : 0 < z i := lt_trans hc h2
      simp only [Ft, phi, h1, max_eq_left h2.le]
      rw [max_eq_right, mul_zero]
      rw [sub_nonpos, le_div_iff₀ hz0]; linarith
  · have : (fun z => Ft i c z u) = fun _ => 0 := by
      funext z; simp [Ft, phi, highestOther, h]
    rw [this]; exact differentiableAt_const _
theorem ES_diff_coord {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 < y j) (i : Fin n) :
    DifferentiableAt ℝ (fun z => endpointSpend z i) y := by
  set c := y i / 2 with hc
  have hc0 : 0 < c := by have := hy i; positivity
  have hci : c < y i := by have := hy i; linarith
  set μr : Measure (Fin n → ℝ) :=
    (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) with hμr
  have : IsFiniteMeasure μr := by
    rw [hμr]
    exact isFiniteMeasure_restrict.2 (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
  set s : Set (Fin n → ℝ) := {z | (∀ j, 0 < z j) ∧ c < z i} with hs
  have hsn : s ∈ nhds y := by
    have h1 : ∀ᶠ z in nhds y, ∀ j, 0 < z j := by
      rw [Filter.eventually_all]
      intro j
      exact continuousAt_const.eventually_lt (continuous_apply j).continuousAt (hy j)
    have h2 : ∀ᶠ z in nhds y, c < z i :=
      continuousAt_const.eventually_lt (continuous_apply i).continuousAt hci
    exact h1.and h2
  have heq : (fun z => endpointSpend z i) =ᶠ[nhds y] fun z => ∫ u, Ft i c z u ∂μr := by
    filter_upwards [hsn] with z hz
    have hz0 : 0 < z i := lt_trans hc0 hz.2
    simp only [endpointSpend, if_pos hz0, ← valueLaw_one_eq.trans hμr.symm]
    simp only [Ft, phi, max_eq_left hz.2.le]
  have hFc := Ft_cont i c hc0
  have hmemI : ∀ᵐ u ∂μr, ∀ j, 0 ≤ u j ∧ u j ≤ 1 := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)] with u hu
    exact fun j => hu j (Set.mem_univ _)
  have hgood := ae_good y hy
  rw [valueLaw_one_eq, ← hμr] at hgood
  have hmeas : ∀ x : Fin n → ℝ, AEStronglyMeasurable (fun u => Ft i c x u) μr := fun x =>
    (hFc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hlip : ∀ᵐ u ∂μr, ∀ x ∈ s, ‖Ft i c x u - Ft i c y u‖ ≤ 2 * ‖x - y‖ := by
    filter_upwards [hmemI] with u hu x hx
    have hu' : ∀ j, |u j| ≤ 1 := fun j => abs_le.2 ⟨by linarith [(hu j).1], (hu j).2⟩
    have ht : 0 ≤ highestOther x u i := ho_nonneg x u i (fun j => (hx.1 j).le) (fun j => (hu j).1)
    have ht' : 0 ≤ highestOther y u i := ho_nonneg y u i (fun j => (hy j).le) (fun j => (hu j).1)
    have h1 := phi_lip (max (x i) c) (max (y i) c) _ _ (lt_of_lt_of_le hc0 (le_max_right _ _))
      (lt_of_lt_of_le hc0 (le_max_right _ _)) ht ht'
    have h2 := ho_lip x y u i hu'
    have h3 : |max (x i) c - max (y i) c| ≤ ‖x - y‖ :=
      (abs_max_sub_max_le_abs _ _ _).trans (by
        have := norm_le_pi_norm (x - y) i
        simpa [Real.norm_eq_abs] using this)
    rw [Real.norm_eq_abs]
    simp only [Ft]
    linarith
  have hbound : ∀ᵐ u ∂μr, ‖Ft i c y u‖ ≤ ‖y‖ := by
    filter_upwards [hmemI] with u hu
    have hu' : ∀ j, |u j| ≤ 1 := fun j => abs_le.2 ⟨by linarith [(hu j).1], (hu j).2⟩
    have ht' : 0 ≤ highestOther y u i := ho_nonneg y u i (fun j => (hy j).le) (fun j => (hu j).1)
    have h0 : highestOther (0 : Fin n → ℝ) u i = 0 := by
      unfold highestOther; split_ifs <;> simp
    have h2 := ho_lip y 0 u i hu'
    rw [h0, sub_zero, sub_zero, abs_of_nonneg ht'] at h2
    have h1 := phi_lip (max (y i) c) (max (y i) c) _ 0 (lt_of_lt_of_le hc0 (le_max_right _ _))
      (lt_of_lt_of_le hc0 (le_max_right _ _)) ht' le_rfl
    simp only [phi, zero_mul, sub_zero, sub_self, abs_zero, add_zero, abs_of_nonneg ht'] at h1
    rw [Real.norm_eq_abs]
    simp only [Ft, phi]
    linarith
  have hint : Integrable (fun u => Ft i c y u) μr :=
    Integrable.mono' (integrable_const ‖y‖) (hmeas y) hbound
  have hF'meas : AEStronglyMeasurable (fun u => fderiv ℝ (fun z => Ft i c z u) y) μr := by
    have hm := measurable_fderiv_with_param ℝ (f := fun u z => Ft i c z u) hFc
    exact (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hdiff : ∀ᵐ u ∂μr, HasFDerivAt (fun z => Ft i c z u)
      (fderiv ℝ (fun z => Ft i c z u) y) y := by
    filter_upwards [hgood] with u hu
    exact (good_diff y hy i c hc0 hci u hu.2.1 hu.2.2).hasFDerivAt
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := μr)
    (F := fun z u => Ft i c z u) (F' := fun u => fderiv ℝ (fun z => Ft i c z u) y)
    (bound := fun _ => 2) hsn (fun x _ => hmeas x) hint hF'meas hlip (integrable_const 2) hdiff
  exact key.2.differentiableAt.congr_of_eventuallyEq heq
end AutobidSPPE.FDA
namespace AutobidSPPE
theorem ES_differentiableAt {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 < y j) :
    DifferentiableAt ℝ (fun z : Fin n → ℝ => fun i => endpointSpend z i) y := by
  rw [differentiableAt_pi]
  exact fun i => FDA.ES_diff_coord y hy i
end AutobidSPPE
end


