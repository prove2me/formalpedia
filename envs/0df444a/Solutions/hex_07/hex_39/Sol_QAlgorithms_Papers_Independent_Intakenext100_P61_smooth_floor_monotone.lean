-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P61.smooth_floor_monotone
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:39:43.932428+00:00
-- url     : https://prove2.me/submissions/a3d417d3-bee6-4e35-adc7-18c7684a9dae

import Definitions.hex_12.hex_a4.Def_QAlgorithms_Papers_Independent_Intakenext100_P61

noncomputable section

open scoped Matrix ComplexConjugate

open QAlgorithms.Papers.Independent.Information100.P63 (logTwo)

open QAlgorithms.Papers.Independent.Dependency50.P35 (supportRank)

open QAlgorithms.Papers.Independent.Bridge50.P40 (entropyInfinity)

open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)

open QAlgorithms.Papers.Independent.Intakenext100.P61

open QAlgorithms

open scoped ComplexOrder

attribute [local instance] Classical.propDecidable

namespace H21

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma logTwo_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : logTwo (x * y) = logTwo x + logTwo y := by
  unfold logTwo; rw [Real.log_mul hx.ne' hy.ne']; ring

lemma logTwo_le {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : logTwo x ≤ logTwo y := by
  unfold logTwo
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_pos (by norm_num)).le

lemma logTwo_lt {x y : ℝ} (hx : 0 < x) (h : x < y) : logTwo x < logTwo y := by
  unfold logTwo
  exact div_lt_div_of_pos_right (Real.log_lt_log hx h) (Real.log_pos (by norm_num))

lemma logTwo_one : logTwo 1 = 0 := by simp [logTwo]

lemma asc_eq (rho : Matrix I I ℂ) (h : rho.IsHermitian) :
    ∃ g : Fin (Fintype.card I) ≃ I, ∀ k, ascEigenvalues rho k = h.eigenvalues (g k) := by
  refine ⟨Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin _)), fun k => ?_⟩
  simp [ascEigenvalues, h, Matrix.IsHermitian.eigenvalues]

lemma asc_nonneg (rho : Matrix I I ℂ) (h : rho.PosSemidef) (k) : 0 ≤ ascEigenvalues rho k := by
  obtain ⟨g, hg⟩ := asc_eq rho h.1
  rw [hg]; exact h.eigenvalues_nonneg _

lemma asc_sum (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) : ∑ k, ascEigenvalues rho k = 1 := by
  obtain ⟨g, hg⟩ := asc_eq rho h.1.1
  simp_rw [hg]
  rw [Equiv.sum_comp g]
  have := h.2.symm.trans h.1.1.trace_eq_sum_eigenvalues
  have h2 := congrArg Complex.re this
  simp at h2
  exact h2.symm

lemma support_sum (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) :
    ∑ k ∈ spectralSupport rho, ascEigenvalues rho k = 1 := by
  rw [← asc_sum rho h]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  have := asc_nonneg rho h.1 k
  simp [spectralSupport] at hk
  linarith

lemma support_nonempty (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) :
    (spectralSupport rho).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have := support_sum rho h
  rw [hne] at this; simp at this

lemma support_card (rho : Matrix I I ℂ) (h : rho.PosSemidef) :
    (spectralSupport rho).card = supportRank rho := by
  obtain ⟨g, hg⟩ := asc_eq rho h.1
  have h1 : supportRank rho = rho.rank := rfl
  rw [h1, h.1.rank_eq_card_non_zero_eigs, spectralSupport, ← Fintype.card_subtype]
  apply Fintype.card_congr
  refine g.subtypeEquiv fun k => ?_
  rw [hg]
  have := h.eigenvalues_nonneg (g k)
  constructor
  · intro h; exact h.ne'
  · intro h'; exact lt_of_le_of_ne this (Ne.symm h')

lemma mem_support_pos {rho : Matrix I I ℂ} {k} (hk : k ∈ spectralSupport rho) :
    0 < ascEigenvalues rho k := by
  simpa [spectralSupport] using hk

lemma support_max (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) :
    finiteMax (spectralSupport rho) (ascEigenvalues rho) = sSup (Set.range h.1.1.eigenvalues) := by
  obtain ⟨g, hg⟩ := asc_eq rho h.1.1
  have hne := support_nonempty rho h
  have hbdd : BddAbove (Set.range h.1.1.eigenvalues) := (Set.finite_range _).bddAbove
  rw [finiteMax, dif_pos hne]
  apply le_antisymm
  · apply Finset.sup'_le
    intro k _
    rw [hg]
    exact le_csSup hbdd ⟨_, rfl⟩
  · obtain ⟨k0, hk0⟩ := hne
    have : Nonempty I := ⟨g k0⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    by_cases hi : g.symm i ∈ spectralSupport rho
    · have := Finset.le_sup' (ascEigenvalues rho) hi
      rw [hg] at this; simpa using this
    · have h1 : ascEigenvalues rho (g.symm i) ≤ 0 := by
        simpa [spectralSupport] using hi
      rw [hg] at h1; simp at h1
      have h2 := Finset.le_sup' (ascEigenvalues rho) hk0
      have h3 := mem_support_pos hk0
      linarith

lemma entropyInfinity_eq (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) :
    entropyInfinity rho = -logTwo (finiteMax (spectralSupport rho) (ascEigenvalues rho)) := by
  rw [support_max rho h, entropyInfinity, dif_pos h.1.1]
  simp [logTwo, Real.logb]

/-- mass of a subset is at most card * max -/
lemma mass_le (r : Fin (Fintype.card I) → ℝ) (s : Finset (Fin (Fintype.card I))) :
    ∑ i ∈ s, r i ≤ (s.card : ℝ) * finiteMax s r := by
  unfold finiteMax
  split_ifs with hs
  · calc ∑ i ∈ s, r i ≤ ∑ i ∈ s, s.sup' hs r := Finset.sum_le_sum fun i hi => Finset.le_sup' r hi
      _ = _ := by simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; simp [hs]

lemma finiteMax_pos {rho : Matrix I I ℂ} {s : Finset (Fin (Fintype.card I))}
    (hs : s ⊆ spectralSupport rho) (hne : s.Nonempty) : 0 < finiteMax s (ascEigenvalues rho) := by
  rw [finiteMax, dif_pos hne]
  obtain ⟨k, hk⟩ := hne
  exact lt_of_lt_of_le (mem_support_pos (hs hk)) (Finset.le_sup' _ hk)

lemma support_mem_ret (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) {e : ℝ} (he : 0 ≤ e) :
    spectralSupport rho ∈ spectralRetentions rho e := by
  simp [spectralRetentions, support_sum rho h, he]

lemma ret_props {rho : Matrix I I ℂ} {e : ℝ} (he : e < 1) {s}
    (hs : s ∈ spectralRetentions rho e) :
    s ⊆ spectralSupport rho ∧ s.Nonempty ∧ 1 - e ≤ ∑ i ∈ s, ascEigenvalues rho i := by
  simp only [spectralRetentions, Finset.mem_filter, Finset.mem_powerset] at hs
  refine ⟨hs.1, ?_, hs.2⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have := hs.2
  rw [hne] at this; simp at this; linarith

lemma ret_zero (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) :
    spectralRetentions rho 0 = {spectralSupport rho} := by
  ext s
  simp only [Finset.mem_singleton]
  constructor
  · intro hs
    obtain ⟨h1, -, h3⟩ := ret_props (by norm_num) hs
    by_contra hne
    obtain ⟨k, hk, hks⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨h1, hne⟩)
    have : ∑ i ∈ s, ascEigenvalues rho i < ∑ i ∈ spectralSupport rho, ascEigenvalues rho i :=
      Finset.sum_lt_sum_of_subset h1 hk hks (mem_support_pos hk)
        (fun j _ _ => asc_nonneg rho h.1 j)
    rw [support_sum rho h] at this
    linarith
  · rintro rfl; exact support_mem_ret rho h le_rfl

end H21

namespace H21

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma finiteMin_ge {α : Type} [DecidableEq α] (S : Finset α) (f : α → ℝ) (c : ℝ)
    (hne : S.Nonempty) (h : ∀ s ∈ S, c ≤ f s) : c ≤ finiteMin S f := by
  rw [finiteMin, dif_pos hne]; exact (Finset.le_inf'_iff _ _).mpr h

lemma finiteMin_le {α : Type} [DecidableEq α] {S : Finset α} (f : α → ℝ) {s : α}
    (hs : s ∈ S) : finiteMin S f ≤ f s := by
  rw [finiteMin, dif_pos ⟨s, hs⟩]; exact Finset.inf'_le _ hs

lemma finiteMin_mem {α : Type} [DecidableEq α] {S : Finset α} (f : α → ℝ)
    (hne : S.Nonempty) : ∃ s ∈ S, finiteMin S f = f s := by
  rw [finiteMin, dif_pos hne]; exact Finset.exists_mem_eq_inf' hne f

lemma ret_val_ge {rho : Matrix I I ℂ} {e : ℝ} (he : e < 1) {s}
    (hs : s ∈ spectralRetentions rho e) :
    1 - e ≤ (s.card : ℝ) * finiteMax s (ascEigenvalues rho) :=
  (ret_props he hs).2.2.trans (mass_le _ s)

lemma ret_mono {rho : Matrix I I ℂ} {e e' : ℝ} (h : e ≤ e') :
    spectralRetentions rho e ⊆ spectralRetentions rho e' := by
  intro s hs
  simp only [spectralRetentions, Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, by linarith⟩

end H21

open H21 in
theorem solution {I : Type} [Fintype I] [DecidableEq I] (rho : Matrix I I ℂ) (hrho : IsDensityMatrix rho)
    (epsilon epsilonSmall : ℝ) (hsmall : 0 ≤ epsilonSmall)
    (horder : epsilonSmall < epsilon) (hone : epsilon < 1) :
    logTwo (1 - epsilon) ≤ smoothSpread rho epsilon ∧
    smoothSpread rho epsilon ≤ smoothSpread rho epsilonSmall := by
  have he : 0 ≤ epsilon := by linarith
  have hge : 1 - epsilon ≤ finiteMin (spectralRetentions rho epsilon) fun s =>
      (s.card : ℝ) * finiteMax s (ascEigenvalues rho) :=
    finiteMin_ge _ _ _ ⟨_, support_mem_ret rho hrho he⟩ fun s hs => ret_val_ge hone hs
  refine ⟨logTwo_le (by linarith) hge, ?_⟩
  obtain ⟨s, hs, hs'⟩ := finiteMin_mem (fun s : Finset (Fin (Fintype.card I)) =>
      (s.card : ℝ) * finiteMax s (ascEigenvalues rho)) ⟨_, support_mem_ret rho hrho hsmall⟩
  unfold smoothSpread
  rw [hs']
  exact logTwo_le (by linarith) (finiteMin_le _ (ret_mono horder.le hs))
