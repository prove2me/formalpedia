-- Prove2me | solution 1 for DimFreeShadow.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T13:17:50.337256+00:00
-- url     : https://prove2.me/submissions/5599b61a-453b-41d2-bbbe-3f6b9fd72174

import Mathlib

section DimFreeShadowHelpers

private lemma continuousOn_finset_sup' {V I : Type} [TopologicalSpace V]
    (s : Finset I) (hs : s.Nonempty) (L : Set V) (f : I → V → ℝ)
    (hfc : ∀ i, ContinuousOn (f i) L) :
    ContinuousOn (fun N => s.sup' hs (fun i => f i N)) L := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hfc i
  | cons i t hi ht ih =>
    have heq : (fun N => (Finset.cons i t hi).sup' (Finset.cons_nonempty hi) (fun j => f j N)) =
        fun N => f i N ⊔ t.sup' ht (fun j => f j N) := by
      ext N; exact Finset.sup'_cons ht (fun j => f j N)
    rw [heq]
    exact (hfc i).sup ih

end DimFreeShadowHelpers

theorem solution {V I : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype I] [Nonempty I] (L : Set V) (hL : L.Nonempty) (hLc : IsCompact L)
    (hLcv : Convex ℝ L) (f : I → V → ℝ) (hfc : ∀ i, ContinuousOn (f i) L)
    (hfa : ∀ i, ∀ x ∈ L, ∀ y ∈ L, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f i (a • x + b • y) = a * f i x + b * f i y) :
    (∃ v : ℝ, ∃ N₀ ∈ L, ∃ π₀ ∈ stdSimplex ℝ I,
      (∀ i, f i N₀ ≤ v) ∧ (∀ N ∈ L, ∃ i, v ≤ f i N) ∧
      (∀ N ∈ L, v ≤ ∑ i, π₀ i * f i N) ∧
      (∀ π ∈ stdSimplex ℝ I, ∃ N ∈ L, ∑ i, π i * f i N ≤ v)) ∧
    ∀ q : ℝ, (∀ π ∈ stdSimplex ℝ I, ∃ N ∈ L, ∑ i, π i * f i N ≤ q) →
      ∃ N ∈ L, ∀ i, f i N ≤ q := by
  classical
  let g : V → ℝ := fun N => Finset.univ.sup' Finset.univ_nonempty (fun i => f i N)
  have hg_cont : ContinuousOn g L := continuousOn_finset_sup' Finset.univ Finset.univ_nonempty L f hfc
  obtain ⟨N₀, hN₀_mem, hN₀_min⟩ := hLc.exists_isMinOn hL hg_cont
  let v : ℝ := g N₀
  have hv_ub : ∀ i, f i N₀ ≤ v := fun i =>
    Finset.le_sup' (f := fun j => f j N₀) (Finset.mem_univ i)
  have hv_lb : ∀ N ∈ L, ∃ i, v ≤ f i N := fun N hN => by
    obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun j => f j N) Finset.univ_nonempty
    refine ⟨i, le_trans (hN₀_min hN) ?_⟩
    exact Finset.sup'_le Finset.univ_nonempty (fun j => f j N) fun j _ => hi_max j (Finset.mem_univ j)
  have hv_primal_all : ∀ π ∈ stdSimplex ℝ I, ∃ N ∈ L, ∑ i, π i * f i N ≤ v := fun π hπ => by
    rw [stdSimplex_eq_inter] at hπ
    have hπ_nn : ∀ i, 0 ≤ π i := fun i => by
      have := Set.mem_iInter.mp hπ.1 i
      exact this
    have hπ_sum : ∑ i, π i = 1 := hπ.2
    refine ⟨N₀, hN₀_mem, ?_⟩
    calc
      ∑ i, π i * f i N₀ ≤ ∑ i, π i * v := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv_ub i) (hπ_nn i)
      _ = (∑ i, π i) * v := (Finset.sum_mul _ _ _).symm
      _ = v := by rw [hπ_sum, one_mul]
  let U : Set (I → ℝ) := {u | ∀ i, u i < v}
  let S : Set (I → ℝ) := (fun N i => f i N) '' L
  have hU_conv : Convex ℝ U := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab i
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hu₂ i
    · have h1 : a * u₁ i < a * v := mul_lt_mul_of_pos_left (hu₁ i) ha_pos
      have h2 : b * u₂ i ≤ b * v := mul_le_mul_of_nonneg_left (hu₂ i).le hb
      have hsum : a * u₁ i + b * u₂ i < a * v + b * v := by linarith
      have hv_eq : a * v + b * v = v := by rw [← add_mul, hab, one_mul]
      simpa [hv_eq] using hsum
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i : I, (fun u : I → ℝ => u i) ⁻¹' Set.Iio v := by
      ext u; simp [U]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun i => isOpen_Iio.preimage (continuous_apply i)
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hLcv hx hy ha hb hab, ?_⟩
    ext i
    exact hfa i x hx y hy a b ha hb hab
  have hdisj : Disjoint U S := by
    rw [Set.disjoint_left]
    rintro u hu ⟨N, hN, rfl⟩
    obtain ⟨i, hi⟩ := hv_lb N hN
    exact absurd (lt_of_le_of_lt hi (hu i)) (lt_irrefl _)
  obtain ⟨ℓ, c, hU_lt, hS_ge⟩ := geometric_hahn_banach_open hU_conv hU_open hS_conv hdisj
  let w : I → ℝ := fun i => ℓ (Pi.single i 1)
  have hℓ_eq : ∀ u : I → ℝ, ℓ u = ∑ i, w i * u i := fun u => by
    have hu_rep : u = ∑ i : I, u i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
    conv_lhs => rw [hu_rep]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hw_nn : ∀ i, 0 ≤ w i := fun i => by
    by_contra hlt
    push Not at hlt
    let u₀ : I → ℝ := fun _ => v - 1
    let t : ℝ := max 1 ((c - ℓ u₀) / (-w i) + 1)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ht_ge : (c - ℓ u₀) / (-w i) + 1 ≤ t := le_max_right _ _
    let u : I → ℝ := u₀ - t • Pi.single i 1
    have hu_mem : u ∈ U := fun j => by
      dsimp [u, u₀]
      by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same, mul_one]
        linarith
      · simp only [Pi.single_eq_of_ne hj, mul_zero, sub_zero]
        linarith
    have hlt_c : ℓ u < c := hU_lt u hu_mem
    have hℓ_u : ℓ u = ℓ u₀ + t * (-w i) := by
      dsimp [u, w]
      rw [map_sub, map_smul, smul_eq_mul]
      ring
    have hneg_w : 0 < -w i := neg_pos.mpr hlt
    have hge_c : c < ℓ u := by
      have h1 : ((c - ℓ u₀) / (-w i) + 1) * (-w i) ≤ t * (-w i) :=
        mul_le_mul_of_nonneg_right ht_ge hneg_w.le
      rw [add_mul, div_mul_cancel₀ _ hneg_w.ne', one_mul] at h1
      linarith
    exact absurd (lt_trans hlt_c hge_c) (lt_irrefl _)
  have hsum_pos : 0 < ∑ i, w i := by
    have hsum_nn : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw_nn i
    rcases eq_or_lt_of_le hsum_nn with h0 | hpos
    · have hw0 : ∀ i, w i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw_nn j).mp h0.symm i (Finset.mem_univ i)
      have hℓ0 : ∀ u, ℓ u = 0 := fun u => by
        rw [hℓ_eq u]
        exact Finset.sum_eq_zero fun i _ => by rw [hw0 i, zero_mul]
      have hu₀ : (fun _ : I => v - 1) ∈ U := fun _ => by linarith
      have hc1 : 0 < c := by simpa [hℓ0] using hU_lt _ hu₀
      have hc2 : c ≤ 0 := by simpa [hℓ0] using hS_ge (fun i => f i N₀) ⟨N₀, hN₀_mem, rfl⟩
      linarith
    · exact hpos
  have hv_le_c : v * ∑ i, w i ≤ c := by
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (v * ∑ i, w i - c) / (2 * ∑ i, w i)
    have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
    let u : I → ℝ := fun _ => v - ε
    have hu_mem : u ∈ U := fun _ => by dsimp [u]; linarith
    have hlt_c : ℓ u < c := hU_lt u hu_mem
    have hℓ_u : ℓ u = (v - ε) * ∑ i, w i := by
      rw [hℓ_eq u]
      dsimp [u]
      rw [← Finset.sum_mul, mul_comm]
    have heq : (v - ε) * ∑ i, w i = (v * ∑ i, w i + c) / 2 := by
      dsimp [ε]
      field_simp [hsum_pos.ne']
      ring
    linarith
  let π₀ : I → ℝ := fun i => w i / ∑ j, w j
  have hπ₀_mem : π₀ ∈ stdSimplex ℝ I := by
    rw [stdSimplex_eq_inter]
    refine ⟨Set.mem_iInter.mpr fun i => ?_, ?_⟩
    · exact div_nonneg (hw_nn i) hsum_pos.le
    · change ∑ i, π₀ i = 1
      dsimp [π₀]
      rw [← Finset.sum_div, div_self hsum_pos.ne']
  have hπ₀_dual : ∀ N ∈ L, v ≤ ∑ i, π₀ i * f i N := fun N hN => by
    have h1 : ∑ i, π₀ i * f i N = ℓ (fun i => f i N) / ∑ j, w j := by
      rw [hℓ_eq (fun i => f i N), Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [π₀]
      ring
    rw [h1, le_div_iff₀ hsum_pos]
    exact hv_le_c.trans (hS_ge (fun i => f i N) ⟨N, hN, rfl⟩)
  refine ⟨⟨v, N₀, hN₀_mem, π₀, hπ₀_mem, hv_ub, hv_lb, hπ₀_dual, hv_primal_all⟩, ?_⟩
  intro q hq
  obtain ⟨N, hN, hN_le⟩ := hq π₀ hπ₀_mem
  have hv_le_q : v ≤ q := (hπ₀_dual N hN).trans hN_le
  exact ⟨N₀, hN₀_mem, fun i => (hv_ub i).trans hv_le_q⟩
