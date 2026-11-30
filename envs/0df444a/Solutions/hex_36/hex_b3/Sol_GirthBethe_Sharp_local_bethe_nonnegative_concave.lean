-- Prove2me | solution 1 for GirthBethe.Sharp.local_bethe_nonnegative_concave
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:23:50.551114+00:00
-- url     : https://prove2.me/submissions/45cb3fe0-9519-4878-a7b7-d264d48b8c59

import Mathlib
import Definitions.hex_52.hex_e2.Def_GirthBethe_Sharp_LocalFunctionals

open Finset Real Set

namespace GBx_CONC

noncomputable def φ (z : ℝ) : ℝ := negMulLog z - negMulLog (1 - z)
noncomputable def ψ (z : ℝ) : ℝ := -log z - log (1 - z) - 2
noncomputable def ψ' (z : ℝ) : ℝ := -z⁻¹ + (1 - z)⁻¹

lemma localBethe_eq {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    GirthBethe.Sharp.localBethe q = ∑ i, φ (q i) := by
  unfold GirthBethe.Sharp.localBethe GirthBethe.Sharp.shannon GirthBethe.Sharp.compEntropy
    FuchsThesis.Types.entropy φ
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [negMulLog]
  ring

lemma continuous_φ : Continuous φ := by
  unfold φ
  exact continuous_negMulLog.sub (continuous_negMulLog.comp (continuous_const.sub continuous_id))

lemma hasDerivAt_φ {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : HasDerivAt φ (ψ z) z := by
  have h1' : (1 - z) ≠ 0 := by linarith
  have A := hasDerivAt_negMulLog h0.ne'
  have B : HasDerivAt (fun z => negMulLog (1 - z)) ((-log (1 - z) - 1) * (-1)) z :=
    (hasDerivAt_negMulLog h1').comp z ((hasDerivAt_id z).const_sub 1)
  have := A.sub B
  unfold φ
  exact this.congr_deriv (by unfold ψ; ring)

lemma hasDerivAt_ψ {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : HasDerivAt ψ (ψ' z) z := by
  have h1' : (1 - z) ≠ 0 := by linarith
  have A := (hasDerivAt_log h0.ne').neg
  have B : HasDerivAt (fun z => log (1 - z)) ((1 - z)⁻¹ * (-1)) z :=
    (hasDerivAt_log h1').comp z ((hasDerivAt_id z).const_sub 1)
  have := (A.sub B).sub_const 2
  unfold ψ
  exact this.congr_deriv (by unfold ψ'; ring)

/-- the key algebraic inequality (Hessian on the tangent space is nonpositive) -/
lemma key {ι : Type*} (s : Finset ι) (v z : ι → ℝ) (hz : ∀ i ∈ s, 0 < z i ∧ z i < 1)
    (hsz : ∑ i ∈ s, z i ≤ 1) (hv : ∑ i ∈ s, v i = 0) :
    ∑ i ∈ s, v i ^ 2 * ψ' (z i) ≤ 0 := by
  classical
  set T := ∑ i ∈ s, v i ^ 2 / z i with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hz i hi).1.le
  have hi : ∀ i ∈ s, v i ^ 2 ≤ T * z i * (1 - z i) := by
    intro i his
    have hzi := hz i his
    have hvi : v i = -∑ j ∈ s.erase i, v j := by
      have := Finset.add_sum_erase s v his
      linarith
    have hTi : T = v i ^ 2 / z i + ∑ j ∈ s.erase i, v j ^ 2 / z j := by
      rw [hT, ← Finset.add_sum_erase s _ his]
    have hzs : ∑ j ∈ s.erase i, z j ≤ 1 - z i := by
      have := Finset.add_sum_erase s z his
      linarith
    have hR0 : 0 ≤ ∑ j ∈ s.erase i, v j ^ 2 / z j :=
      Finset.sum_nonneg fun j hj => div_nonneg (sq_nonneg _) (hz j (Finset.mem_of_mem_erase hj)).1.le
    -- v_i^2 ≤ R * (1 - z_i), R = ∑_{j ≠ i} v_j^2/z_j
    have hC : v i ^ 2 ≤ (∑ j ∈ s.erase i, v j ^ 2 / z j) * (1 - z i) := by
      rcases (Finset.sum_nonneg fun j hj => (hz j (Finset.mem_of_mem_erase hj)).1.le :
          0 ≤ ∑ j ∈ s.erase i, z j).lt_or_eq with hpos | hzero
      · have hS := Finset.sq_sum_div_le_sum_sq_div (s.erase i) v
          (g := z) fun j hj => (hz j (Finset.mem_of_mem_erase hj)).1
        rw [div_le_iff₀ hpos] at hS
        rw [hvi, neg_sq]
        calc (∑ j ∈ s.erase i, v j) ^ 2 ≤ (∑ j ∈ s.erase i, v j ^ 2 / z j) * ∑ j ∈ s.erase i, z j := hS
          _ ≤ _ := mul_le_mul_of_nonneg_left hzs hR0
      · have hzj : ∀ j ∈ s.erase i, z j = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
            (hz j (Finset.mem_of_mem_erase hj)).1.le)).1 hzero.symm
          exact this
        have hempty : s.erase i = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          have := hzj j hj
          have := (hz j (Finset.mem_of_mem_erase hj)).1
          linarith
        rw [hvi, hempty]
        simp
    have hz0 := hzi.1
    have h1z : 0 < 1 - z i := by linarith [hzi.2]
    rw [hTi]
    have e : v i ^ 2 / z i * z i = v i ^ 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hC hz0.le]
  have hsum : ∑ i ∈ s, v i ^ 2 * (1 - z i)⁻¹ ≤ T := by
    calc ∑ i ∈ s, v i ^ 2 * (1 - z i)⁻¹ ≤ ∑ i ∈ s, T * z i := by
          refine Finset.sum_le_sum fun i his => ?_
          have h1z : 0 < 1 - z i := by linarith [(hz i his).2]
          rw [← div_eq_mul_inv, div_le_iff₀ h1z]
          linarith [hi i his]
      _ = T * ∑ i ∈ s, z i := by rw [Finset.mul_sum]
      _ ≤ T * 1 := mul_le_mul_of_nonneg_left hsz hT0
      _ = T := mul_one T
  have : ∑ i ∈ s, v i ^ 2 * ψ' (z i) = ∑ i ∈ s, v i ^ 2 * (1 - z i)⁻¹ - T := by
    rw [hT, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ψ'; rw [div_eq_mul_inv]; ring
  linarith

lemma coord_mem {ι : Type*} [Fintype ι] {x y : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι)
    (hy : y ∈ stdSimplex ℝ ι) (i : ι) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hv : y i - x i ≠ 0) :
    0 < x i + t * (y i - x i) ∧ x i + t * (y i - x i) < 1 := by
  have hx0 := hx.1 i
  have hy0 := hy.1 i
  have hx1 : x i ≤ 1 := by
    rw [← hx.2]; exact Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
  have hy1 : y i ≤ 1 := by
    rw [← hy.2]; exact Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)
  obtain ⟨t0, t1⟩ := ht
  constructor
  · by_contra h
    push Not at h
    have a : (1 - t) * x i = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 t1.le) hx0, mul_nonneg t0.le hy0]
    have b : t * y i = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 t1.le) hx0, mul_nonneg t0.le hy0]
    have : x i = 0 := by
      rcases mul_eq_zero.1 a with h | h
      · linarith
      · exact h
    have : y i = 0 := by
      rcases mul_eq_zero.1 b with h | h
      · linarith
      · exact h
    exact hv (by linarith)
  · by_contra h
    push Not at h
    have a : (1 - t) * (1 - x i) = 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 t1.le) (sub_nonneg.2 hx1), mul_nonneg t0.le (sub_nonneg.2 hy1)]
    have b : t * (1 - y i) = 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 t1.le) (sub_nonneg.2 hx1), mul_nonneg t0.le (sub_nonneg.2 hy1)]
    have : x i = 1 := by
      rcases mul_eq_zero.1 a with h | h
      · linarith
      · linarith
    have : y i = 1 := by
      rcases mul_eq_zero.1 b with h | h
      · linarith
      · linarith
    exact hv (by linarith)

lemma segment_concave {ι : Type*} [Fintype ι] {x y : ι → ℝ} (hx : x ∈ stdSimplex ℝ ι)
    (hy : y ∈ stdSimplex ℝ ι) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => ∑ i, φ (x i + t * (y i - x i))) := by
  classical
  set v : ι → ℝ := fun i => y i - x i with hvdef
  set g : ℝ → ℝ := fun t => ∑ i, φ (x i + t * v i) with hg
  set h : ℝ → ℝ := fun t => ∑ i, v i * ψ (x i + t * v i) with hh
  set k : ℝ → ℝ := fun t => ∑ i, v i ^ 2 * ψ' (x i + t * v i) with hk
  have hgd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (h t) t := by
    intro t ht
    rw [hg, hh]
    refine HasDerivAt.fun_sum fun i _ => ?_
    by_cases hv : v i = 0
    · simp only [hv, mul_zero, add_zero, zero_mul]
      exact hasDerivAt_const t _
    · obtain ⟨a, b⟩ : 0 < x i + t * v i ∧ x i + t * v i < 1 := coord_mem hx hy i ht hv
      have hl : HasDerivAt (fun t => x i + t * v i) (v i) t := by
        simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (x i)
      rw [mul_comm]
      exact (hasDerivAt_φ a b).comp t hl
  have hhd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (k t) t := by
    intro t ht
    rw [hh, hk]
    refine HasDerivAt.fun_sum fun i _ => ?_
    by_cases hv : v i = 0
    · simp only [hv, zero_mul]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact hasDerivAt_const t _
    · obtain ⟨a, b⟩ : 0 < x i + t * v i ∧ x i + t * v i < 1 := coord_mem hx hy i ht hv
      have hl : HasDerivAt (fun t => x i + t * v i) (v i) t := by
        simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (x i)
      have e : v i ^ 2 * ψ' (x i + t * v i) = v i * (ψ' (x i + t * v i) * v i) := by ring
      rw [e]
      exact ((hasDerivAt_ψ a b).comp t hl).const_mul (v i)
  have hk0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, k t ≤ 0 := by
    intro t ht
    have hsub : k t = ∑ i ∈ univ.filter (fun i => v i ≠ 0), v i ^ 2 * ψ' (x i + t * v i) := by
      rw [hk, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hv
      · rfl
      · push Not at hv; simp [hv]
    rw [hsub]
    apply key
    · intro i hi
      exact coord_mem hx hy i ht (Finset.mem_filter.1 hi).2
    · have hz0 : ∀ i, 0 ≤ x i + t * v i := by
        intro i
        have := hx.1 i; have := hy.1 i
        have : x i + t * v i = (1 - t) * x i + t * y i := by simp only [hvdef]; ring
        rw [this]
        exact add_nonneg (mul_nonneg (by linarith [ht.2]) (hx.1 i)) (mul_nonneg ht.1.le (hy.1 i))
      calc ∑ i ∈ univ.filter (fun i => v i ≠ 0), (x i + t * v i) ≤ ∑ i, (x i + t * v i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hz0 i
        _ = 1 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [hvdef, Finset.sum_sub_distrib, hx.2, hy.2]; ring
    · have h3 : ∑ i, v i = 0 := by
        simp only [hvdef, Finset.sum_sub_distrib, hx.2, hy.2, sub_self]
      have h2 : ∑ i ∈ univ.filter (fun i => ¬ v i ≠ 0), v i = 0 :=
        Finset.sum_eq_zero fun i hi => by simpa using (Finset.mem_filter.1 hi).2
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => v i ≠ 0) v, h2, add_zero] at h3
      exact h3
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    rw [hg]
    apply Continuous.continuousOn
    exact continuous_finsetSum _ fun i _ =>
      continuous_φ.comp (continuous_const.add (continuous_id.mul continuous_const))
  have hint : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Icc
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) hcont
  · rw [hint]
    intro t ht
    exact (hgd t ht).differentiableAt.differentiableWithinAt
  · rw [hint]
    have hanti : AntitoneOn h (Set.Ioo 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
      · intro t ht
        exact (hhd t ht).continuousAt.continuousWithinAt
      · rw [interior_Ioo]
        intro t ht
        exact (hhd t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Ioo]
        intro t ht
        rw [(hhd t ht).deriv]
        exact hk0 t ht
    intro a ha b hb hab
    rw [(hgd a ha).deriv, (hgd b hb).deriv]
    exact hanti ha hb hab

lemma concave_localBethe {ι : Type*} [Fintype ι] :
    ConcaveOn ℝ (stdSimplex ℝ ι) GirthBethe.Sharp.localBethe := by
  refine ⟨convex_stdSimplex ℝ ι, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := (segment_concave hx hy).2 (x := 0) (by simp) (y := 1) (by simp) ha hb hab
  simp only [smul_eq_mul, zero_mul, add_zero, mul_one, zero_add, one_mul] at hc
  rw [localBethe_eq, localBethe_eq, localBethe_eq]
  have e1 : (a • x + b • y) = fun i => x i + b * (y i - x i) := by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : a = 1 - b := by linarith
    rw [this]; ring
  rw [e1]
  simpa [smul_eq_mul] using hc

lemma localBethe_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    GirthBethe.Sharp.localBethe (Pi.single i (1 : ℝ)) = 0 := by
  rw [localBethe_eq]
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold φ
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_apply, h]

lemma localBethe_nonneg {ι : Type*} [Fintype ι] (q : ι → ℝ) (hq : q ∈ stdSimplex ℝ ι) :
    0 ≤ GirthBethe.Sharp.localBethe q := by
  classical
  have hJ := (concave_localBethe (ι := ι)).le_map_sum (t := univ) (w := q)
    (p := fun i => Pi.single i (1 : ℝ)) (fun i _ => hq.1 i) hq.2
    (fun i _ => single_mem_stdSimplex ℝ i)
  have hsum : ∑ i, q i • (Pi.single i (1 : ℝ) : ι → ℝ) = q := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum] at hJ
  simp only [localBethe_single, smul_zero, Finset.sum_const_zero] at hJ
  exact hJ

end GBx_CONC

open GirthBethe.Sharp in
theorem solution (d : ℕ) (hd : 1 ≤ d) :
    (∀ q ∈ stdSimplex ℝ (Fin d), 0 ≤ localBethe q) ∧
      ConcaveOn ℝ (stdSimplex ℝ (Fin d)) localBethe :=
  ⟨fun q hq => GBx_CONC.localBethe_nonneg q hq, GBx_CONC.concave_localBethe⟩
