-- Prove2me | solution 1 for IteratedLP.Gaussian.lemma_7_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:14:10.77462+00:00
-- url     : https://prove2.me/submissions/4d528d36-71f9-4340-b54b-763c9bae7907

import Mathlib
import Definitions.hex_b0.hex_69.Def_IteratedLP_Gaussian_Model

open MeasureTheory ProbabilityTheory

theorem gauss_pi_ac : ∀ n : ℕ, Measure.pi (fun _ : Fin n => gaussianReal 0 1) ≪
    Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
  | 0 => by
    intro s hs
    rw [Measure.pi_of_empty (x := Fin.elim0)] at hs ⊢
    exact hs
  | n + 1 => by
    intro s hs
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0)
    have h2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0)
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hs' : s = e ⁻¹' (e.symm ⁻¹' s) := by ext x; simp
    rw [hs'] at hs ⊢
    rw [h1.measure_preimage_equiv]
    rw [h2.measure_preimage_equiv] at hs
    have hac : (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1) ≪
        (volume : Measure ℝ).prod (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) :=
      (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod (gauss_pi_ac n)
    exact hac hs

theorem gauss_subspace_null (N : ℕ) (W : Submodule ℝ (Fin N → ℝ)) (hW : W ≠ ⊤) :
    IteratedLP.Gaussian.stdGaussVec N (W : Set (Fin N → ℝ)) = 0 := by
  apply gauss_pi_ac N
  have := Measure.addHaar_submodule (volume : Measure (Fin N → ℝ)) W hW
  simpa [MeasureTheory.volume_pi] using this

theorem dual_vec_of_notMem {N : ℕ} (W : Submodule ℝ (Fin N → ℝ)) (v : Fin N → ℝ)
    (hv : v ∉ W) : ∃ d : Fin N → ℝ, (∀ w ∈ W, ∑ j, d j * w j = 0) ∧ ∑ j, v j * d j ≠ 0 := by
  obtain ⟨f, hf, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  have hfy : ∀ y : Fin N → ℝ, f y = ∑ j, f (Pi.single j 1) * y j := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ y]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]; congr 2; ext k; simp [Pi.single_apply, eq_comm]
  refine ⟨fun j => f (Pi.single j 1), ?_, ?_⟩
  · intro w hw
    rw [← hfy]
    have : f w ∈ W.map f := Submodule.mem_map_of_mem hw
    rw [hW] at this
    simpa using this
  · have := hfy v
    rw [this] at hf
    simpa [mul_comm] using hf

open IteratedLP.Gaussian in
theorem perturb_zero {M N : ℕ} (A : Fin M → Fin N → ℝ) (v : Fin N → ℝ) (κ : ℝ)
    (xprev x d : Fin N → ℝ) (hx : x ∈ optSet A v κ xprev)
    (hdj : ∀ j, |x j| = 1 → d j = 0)
    (hdi : ∀ i, ∑ j, A i j * x j = κ → ∑ j, A i j * d j = 0) :
    ∑ j, v j * d j = 0 := by
  obtain ⟨⟨hbox, hrow, hfro⟩, hopt⟩ := hx
  have hc : ∀ᶠ t in nhds (0:ℝ), (fun j => x j + t * d j) ∈ feasibleSet A κ xprev := by
    have hj : ∀ j, ∀ᶠ t in nhds (0:ℝ), |x j + t * d j| ≤ 1 := by
      intro j
      by_cases h : |x j| = 1
      · filter_upwards with t
        simp [hdj j h, h]
      · have hlt : |x j| < 1 := lt_of_le_of_ne (hbox j) h
        have hcont : Continuous (fun t : ℝ => |x j + t * d j|) := by fun_prop
        have ht := hcont.tendsto 0
        simp only [zero_mul, add_zero] at ht
        exact (ht.eventually (gt_mem_nhds hlt)).mono fun t ht => ht.le
    have hi : ∀ i, ∀ᶠ t in nhds (0:ℝ), κ ≤ ∑ j, A i j * (x j + t * d j) := by
      intro i
      have hsplit : ∀ t : ℝ, ∑ j, A i j * (x j + t * d j) =
          ∑ j, A i j * x j + t * ∑ j, A i j * d j := by
        intro t
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      by_cases h : ∑ j, A i j * x j = κ
      · filter_upwards with t
        rw [hsplit, hdi i h]; linarith
      · have hlt : κ < ∑ j, A i j * x j := lt_of_le_of_ne (hrow i) (Ne.symm h)
        have hcont : Continuous (fun t : ℝ => ∑ j, A i j * x j + t * ∑ j, A i j * d j) := by
          fun_prop
        have ht := hcont.tendsto 0
        simp only [zero_mul, add_zero] at ht
        exact (ht.eventually (lt_mem_nhds hlt)).mono fun t ht => by rw [hsplit]; exact ht.le
    have hf : ∀ j, ∀ᶠ t in nhds (0:ℝ), |xprev j| = 1 → x j + t * d j = xprev j := by
      intro j
      filter_upwards with t
      intro h
      have h1 : x j = xprev j := hfro j h
      have h2 : |x j| = 1 := by rw [h1]; exact h
      simp [hdj j h2, h1]
    filter_upwards [Filter.eventually_all.2 hj, Filter.eventually_all.2 hi,
      Filter.eventually_all.2 hf] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hc
  have key : ∀ t : ℝ, |t| < ε → t * ∑ j, v j * d j ≤ 0 := by
    intro t ht
    have hfeas := hball (y := t) (by simpa [Real.dist_eq] using ht)
    have := hopt _ hfeas
    have hsplit : ∑ j, v j * (x j + t * d j) = ∑ j, v j * x j + t * ∑ j, v j * d j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have h1 := key (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  have h2 := key (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  have hpos : 0 < ε / 2 := by linarith
  nlinarith

open IteratedLP.Gaussian in
open scoped Classical in
theorem solution (M N : ℕ) (A : Fin M → Fin N → ℝ) (κt : ℝ) (xprev : Fin N → ℝ)
    (hstrict : ∃ y ∈ feasibleSet A κt xprev, ∀ i, κt < ∑ j, A i j * y j) :
    ∀ᵐ v ∂(stdGaussVec N), ∀ x ∈ optSet A v κt xprev,
      (Finset.univ.filter (fun j => |xprev j| ≠ 1)).card ≤
        (Finset.univ.filter (fun j => |xprev j| ≠ 1 ∧ |x j| = 1)).card +
          (Finset.univ.filter (fun i => ∑ j, A i j * x j = κt)).card := by
  let gens : Finset (Fin M) → Finset (Fin N) → Finset (Fin N → ℝ) := fun R J =>
    R.image (fun i => A i) ∪ J.image (fun j => Pi.single j (1:ℝ))
  let W : Finset (Fin M) → Finset (Fin N) → Submodule ℝ (Fin N → ℝ) := fun R J =>
    Submodule.span ℝ (gens R J : Set (Fin N → ℝ))
  let bad : Set (Fin N → ℝ) := ⋃ R : Finset (Fin M), ⋃ J : Finset (Fin N),
    {v | W R J ≠ ⊤ ∧ v ∈ W R J}
  have hbad : stdGaussVec N bad = 0 := by
    refine measure_iUnion_null fun R => measure_iUnion_null fun J => ?_
    by_cases hW : W R J = ⊤
    · simp [hW]
    · exact measure_mono_null (fun v hv => hv.2) (gauss_subspace_null N (W R J) hW)
  have hae : ∀ᵐ v ∂(stdGaussVec N), v ∉ bad := measure_eq_zero_iff_ae_notMem.1 hbad
  filter_upwards [hae] with v hv x hx
  set R := Finset.univ.filter (fun i => ∑ j, A i j * x j = κt) with hR
  set J := Finset.univ.filter (fun j => |x j| = 1) with hJ
  have htop : W R J = ⊤ := by
    by_contra hW
    have hvW : v ∈ W R J := by
      by_contra hvW
      obtain ⟨d, hd, hvd⟩ := dual_vec_of_notMem (W R J) v hvW
      apply hvd
      apply perturb_zero A v κt xprev x d hx
      · intro j hj
        have hmem : Pi.single j (1:ℝ) ∈ W R J := Submodule.subset_span (by
          simp only [gens, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
          exact Or.inr ⟨j, by simp [hJ, hj], rfl⟩)
        have := hd _ hmem
        simpa [Pi.single_apply] using this
      · intro i hi
        have hmem : A i ∈ W R J := Submodule.subset_span (by
          simp only [gens, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
          exact Or.inl ⟨i, by simp [hR, hi], rfl⟩)
        have := hd _ hmem
        rw [← this]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact hv (Set.mem_iUnion.2 ⟨R, Set.mem_iUnion.2 ⟨J, hW, hvW⟩⟩)
  have hrank : N ≤ R.card + J.card := by
    have h1 : Module.finrank ℝ (W R J) ≤ (gens R J).card := finrank_span_finset_le_card _
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    have h2 : (gens R J).card ≤ R.card + J.card := by
      refine (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
    omega
  have hJle : J.card ≤ (Finset.univ.filter (fun j => |xprev j| ≠ 1 ∧ |x j| = 1)).card +
      (Finset.univ.filter (fun j => |xprev j| = 1)).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro j hj
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : |xprev j| = 1
    · exact Or.inr h
    · exact Or.inl ⟨h, hj⟩
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (fun j => |xprev j| = 1)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hfe : (Finset.univ.filter (fun j => |xprev j| ≠ 1)).card =
      (Finset.univ.filter (fun j => ¬ |xprev j| = 1)).card := by
    congr 1
  omega
