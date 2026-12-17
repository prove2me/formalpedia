-- Prove2me | solution 1 for LeeYangTensors.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:23:52.61804+00:00
-- url     : https://prove2.me/submissions/e3806b55-acc0-4460-a3ea-b2ee47242c66

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic

open Filter Topology

open LeeYangTensors

namespace LY1



/-- Splitting off the first bit of a bit string. -/
def consEquiv2 (k : ℕ) : Fin 2 × (Fin k → Fin 2) ≃ (Fin (k + 1) → Fin 2) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv p := by
    rcases p with ⟨b, x⟩
    simp
  right_inv v := by
    simp

/-- Expansion of the generating polynomial in the first variable:
`f_ψ(z) = A_0(z') + z_0 A_1(z')`. -/
lemma genPoly_cons {k : ℕ} (ψ : Tensor (k + 1)) (z : Fin (k + 1) → ℂ) :
    genPoly ψ z = genPoly (slice ψ 0) (Fin.tail z) + z 0 * genPoly (slice ψ 1) (Fin.tail z) := by
  unfold genPoly slice
  rw [← (consEquiv2 k).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [consEquiv2, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    rw [if_neg (by decide), one_mul]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [consEquiv2, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail, if_true]
    ring

/-- A tensor whose generating polynomial vanishes identically is zero. -/
lemma eq_zero_of_genPoly : ∀ {m : ℕ} (ψ : Tensor m), (∀ z, genPoly ψ z = 0) → ψ = 0
  | 0, ψ, h => by
      funext x
      have h0 := h (fun _ => 0)
      unfold genPoly at h0
      rw [Finset.sum_eq_single x (fun y _ hy => absurd (Subsingleton.elim y x) hy)
        (fun hx => absurd (Finset.mem_univ x) hx)] at h0
      simpa using h0
  | k + 1, ψ, h => by
      have h0 : ∀ z', genPoly (slice ψ 0) z' = 0 := by
        intro z'
        have := h (Fin.cons 0 z')
        rw [genPoly_cons] at this
        simpa using this
      have h1 : ∀ z', genPoly (slice ψ 1) z' = 0 := by
        intro z'
        have := h (Fin.cons 1 z')
        rw [genPoly_cons, h0] at this
        simpa using this
      have e0 := eq_zero_of_genPoly (slice ψ 0) h0
      have e1 := eq_zero_of_genPoly (slice ψ 1) h1
      funext x
      rw [← Fin.cons_self_tail x]
      have hb : ∀ b : Fin 2, ψ (Fin.cons b (Fin.tail x)) = 0 := by
        intro b
        fin_cases b
        · exact congrFun e0 (Fin.tail x)
        · exact congrFun e1 (Fin.tail x)
      exact hb _

/-- The restriction of the generating polynomial to the complex line `t ↦ z₀ + t d`. -/
noncomputable def restr {n : ℕ} (φ : Tensor n) (z0 d : Fin n → ℂ) (t : ℂ) : ℂ :=
  genPoly φ (fun a => z0 a + t * d a)

lemma restr_differentiable {n : ℕ} (φ : Tensor n) (z0 d : Fin n → ℂ) :
    Differentiable ℂ (restr φ z0 d) := by
  unfold restr genPoly
  apply Differentiable.fun_sum
  intro x _
  apply Differentiable.mul (differentiable_const _)
  apply Differentiable.fun_finsetProd
  intro a _
  by_cases h : x a = 1
  · simp only [h, if_true]
    fun_prop
  · simp only [h, if_false]
    fun_prop

lemma restr_zero {n : ℕ} (φ : Tensor n) (z0 d : Fin n → ℂ) : restr φ z0 d 0 = genPoly φ z0 := by
  simp [restr]

/-- Uniform control of the difference of two restrictions on a closed disk. -/
lemma restr_sub_le {n : ℕ} (φ ψ : Tensor n) (z0 d : Fin n → ℂ) (ρ : ℝ) (t : ℂ) (ht : ‖t‖ ≤ ρ) :
    ‖restr φ z0 d t - restr ψ z0 d t‖ ≤
      (∑ x, ‖φ x - ψ x‖) * ∏ a, (1 + ‖z0 a‖ + ρ * ‖d a‖) := by
  unfold restr genPoly
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
  rw [← sub_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_prod]
  apply Finset.prod_le_prod
  · intro a _
    exact norm_nonneg _
  · intro a _
    have hρ : 0 ≤ ρ := le_trans (norm_nonneg _) ht
    split_ifs
    · calc ‖z0 a + t * d a‖ ≤ ‖z0 a‖ + ‖t * d a‖ := norm_add_le _ _
        _ = ‖z0 a‖ + ‖t‖ * ‖d a‖ := by rw [norm_mul]
        _ ≤ 1 + ‖z0 a‖ + ρ * ‖d a‖ := by
          nlinarith [norm_nonneg (d a), norm_nonneg (z0 a)]
    · rw [norm_one]
      have := norm_nonneg (z0 a)
      have := norm_nonneg (d a)
      nlinarith


/-- Hurwitz's theorem for generating polynomials: an entrywise limit of tensors in `LY_n(r)`
that is not zero lies in `LY_n(r)`. -/
theorem lyn_of_tendsto {n : ℕ} (r : Fin n → ℝ) (ψs : ℕ → Tensor n) (ψ : Tensor n)
    (hlim : ∀ x, Tendsto (fun j => ψs j x) atTop (𝓝 (ψ x)))
    (hLY : ∀ j, 1 ≤ j → IsLYn r (ψs j)) (hψ : ψ ≠ 0) :
    IsLYn r ψ := by
  refine ⟨(hLY 1 le_rfl).1, ?_⟩
  intro z0 hz0 hzero
  -- a point where the generating polynomial of `ψ` does not vanish
  obtain ⟨w, hw⟩ : ∃ w, genPoly ψ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hψ (eq_zero_of_genPoly ψ hcon)
  set d : Fin n → ℂ := w - z0 with hd
  have hF1 : restr ψ z0 d 1 = genPoly ψ w := by
    unfold restr
    congr 1
    funext a
    simp [hd]
  -- isolated zeros of the one-variable restriction of `f_ψ`
  have hana : AnalyticAt ℂ (restr ψ z0 d) 0 := (restr_differentiable ψ z0 d).analyticAt 0
  rcases hana.eventually_eq_zero_or_eventually_ne_zero with hev | hev
  · have hon : AnalyticOnNhd ℂ (restr ψ z0 d) Set.univ :=
      fun t _ => (restr_differentiable ψ z0 d).analyticAt t
    have heq := hon.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) hev
    have h1 : restr ψ z0 d 1 = 0 := heq (Set.mem_univ 1)
    rw [hF1] at h1
    exact hw h1
  · -- the line stays in the polydisk near `t = 0`
    have hUopen : IsOpen {t : ℂ | ∀ a, ‖z0 a + t * d a‖ < r a} := by
      have hset : {t : ℂ | ∀ a, ‖z0 a + t * d a‖ < r a} =
          ⋂ a, {t : ℂ | ‖z0 a + t * d a‖ < r a} := by
        ext t
        simp
      rw [hset]
      apply isOpen_iInter_of_finite
      intro a
      exact isOpen_lt (by fun_prop) continuous_const
    have hU0 : (0 : ℂ) ∈ {t : ℂ | ∀ a, ‖z0 a + t * d a‖ < r a} := by
      simpa using hz0
    obtain ⟨ε', hε'pos, hε'⟩ := Metric.isOpen_iff.mp hUopen 0 hU0
    obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hev
    set ρ : ℝ := min ε ε' / 2 with hρ
    have hρpos : 0 < ρ := by positivity
    have hρε : ρ < ε := by
      have := min_le_left ε ε'
      linarith
    have hρε' : ρ < ε' := by
      have := min_le_right ε ε'
      linarith
    -- the minimum `m > 0` of `|f_ψ|` on the circle `|t| = ρ`
    have hsph : IsCompact (Metric.sphere (0 : ℂ) ρ) := isCompact_sphere 0 ρ
    have hne : (Metric.sphere (0 : ℂ) ρ).Nonempty := by
      refine ⟨(ρ : ℂ), ?_⟩
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos]
    obtain ⟨t0, ht0, hmin⟩ :=
      hsph.exists_isMinOn hne (restr_differentiable ψ z0 d).continuous.norm.continuousOn
    set m : ℝ := ‖restr ψ z0 d t0‖ with hm
    have hmpos : 0 < m := by
      have ht0n : ‖t0‖ = ρ := by simpa using ht0
      have hmem : t0 ∈ Metric.ball (0 : ℂ) ε ∩ {(0 : ℂ)}ᶜ := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, ht0n]
          exact hρε
        · intro h0
          rw [Set.mem_singleton_iff] at h0
          rw [h0, norm_zero] at ht0n
          linarith
      exact norm_pos_iff.mpr (hε hmem)
    -- uniform convergence on the closed disk and convergence at the centre
    set M : ℝ := ∏ a, (1 + ‖z0 a‖ + ρ * ‖d a‖) with hM
    have hS : Tendsto (fun j => ∑ x, ‖ψs j x - ψ x‖) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin n → Fin 2))
        (fun x _ => ((hlim x).sub_const (ψ x)).norm)
      simpa using h
    have hg0 : Tendsto (fun j => restr (ψs j) z0 d 0) atTop (𝓝 0) := by
      have h : Tendsto (fun j => genPoly (ψs j) z0) atTop (𝓝 (genPoly ψ z0)) := by
        unfold genPoly
        exact tendsto_finsetSum _ (fun x _ => (hlim x).mul tendsto_const_nhds)
      rw [hzero] at h
      simpa [restr_zero] using h
    have hev1 : ∀ᶠ j in atTop, (∑ x, ‖ψs j x - ψ x‖) * M < m / 2 := by
      have h := hS.mul_const M
      rw [zero_mul] at h
      exact h.eventually (gt_mem_nhds (by positivity))
    have hev2 : ∀ᶠ j in atTop, ‖restr (ψs j) z0 d 0‖ < m / 2 := by
      have h := hg0.norm
      rw [norm_zero] at h
      exact h.eventually (gt_mem_nhds (by positivity))
    obtain ⟨j, ⟨hj1, hj2⟩, hj3⟩ := (((eventually_ge_atTop 1).and hev1).and hev2).exists
    -- the restriction of `f_{ψ_j}` has no zero on the closed disk of radius `ρ`
    have hnz : ∀ t : ℂ, ‖t‖ ≤ ρ → restr (ψs j) z0 d t ≠ 0 := by
      intro t ht
      apply (hLY j hj1).2
      intro a
      have hmem : t ∈ Metric.ball (0 : ℂ) ε' := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      exact hε' hmem a
    -- on the circle, `|f_{ψ_j}| > m/2`
    have hsphere : ∀ t ∈ Metric.sphere (0 : ℂ) ρ,
        ‖(fun t => (restr (ψs j) z0 d t)⁻¹) t‖ ≤ (m / 2)⁻¹ := by
      intro t ht
      have htn : ‖t‖ = ρ := by simpa using ht
      have h1 : m ≤ ‖restr ψ z0 d t‖ := isMinOn_iff.mp hmin t ht
      have h2 : ‖restr (ψs j) z0 d t - restr ψ z0 d t‖ < m / 2 :=
        lt_of_le_of_lt (restr_sub_le (ψs j) ψ z0 d ρ t htn.le) hj2
      have h3 : m / 2 < ‖restr (ψs j) z0 d t‖ := by
        have := norm_sub_norm_le (restr ψ z0 d t) (restr (ψs j) z0 d t)
        rw [norm_sub_rev] at this
        linarith
      show ‖(restr (ψs j) z0 d t)⁻¹‖ ≤ (m / 2)⁻¹
      rw [norm_inv]
      exact inv_anti₀ (by positivity) h3.le
    -- maximum modulus principle for `1 / f_{ψ_j}` on the disk
    have hdc : DiffContOnCl ℂ (fun t => (restr (ψs j) z0 d t)⁻¹) (Metric.ball (0 : ℂ) ρ) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball (0 : ℂ) hρpos.ne']
      intro t ht
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.inv ((restr_differentiable (ψs j) z0 d) t)
      apply hnz t
      simpa using ht
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
      (fun t ht => hsphere t (by rwa [frontier_ball (0 : ℂ) hρpos.ne'] at ht))
      (subset_closure (Metric.mem_ball_self hρpos))
    have hne0 : restr (ψs j) z0 d 0 ≠ 0 := hnz 0 (by rw [norm_zero]; exact hρpos.le)
    have hpos : 0 < ‖restr (ψs j) z0 d 0‖ := norm_pos_iff.mpr hne0
    have hmax' : ‖restr (ψs j) z0 d 0‖⁻¹ ≤ (m / 2)⁻¹ := by
      have := hmax
      simp only [norm_inv] at this
      exact this
    rw [inv_le_inv₀ hpos (by positivity)] at hmax'
    linarith

/-- Splitting a bit string at position `i`. -/
def insEquiv (k : ℕ) (i : Fin (k + 1)) : Fin 2 × (Fin k → Fin 2) ≃ (Fin (k + 1) → Fin 2) where
  toFun p := Fin.insertNth i p.1 p.2
  invFun v := (v i, fun j => v (i.succAbove j))
  left_inv p := by
    rcases p with ⟨b, x⟩
    simp
  right_inv v := Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩

/-- Substituting the constant `c` for the variable `z_i` in `f_ψ`. -/
lemma genPoly_insertNth {k : ℕ} (ψ : Tensor (k + 1)) (i : Fin (k + 1)) (c : ℂ) (z : Fin k → ℂ) :
    genPoly ψ (Fin.insertNth i c z) =
      genPoly (fun x => ψ (Fin.insertNth i 0 x) + c * ψ (Fin.insertNth i 1 x)) z := by
  unfold genPoly
  rw [← (insEquiv k i).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [insEquiv, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  simp <;> ring

lemma genPoly_const_mul {k : ℕ} (a : ℂ) (φ : Tensor k) (z : Fin k → ℂ) :
    genPoly (fun x => a * φ x) z = a * genPoly φ z := by
  unfold genPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring


/-- The two-variable inequality behind the Asano–Ruelle contraction: if
`a + z₁ b + z₂ c + z₁ z₂ d` has no zero on the bidisk `|z₁| < r₁, |z₂| < r₂`, then
`r₁ r₂ |d| ≤ |a|`. -/
lemma asano {a b c d : ℂ} {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h : ∀ z1 z2 : ℂ, ‖z1‖ < r1 → ‖z2‖ < r2 → a + z1 * b + z2 * c + z1 * z2 * d ≠ 0) :
    r1 * r2 * ‖d‖ ≤ ‖a‖ := by
  -- for fixed `z₂`, the affine function of `z₁` has no zero in `|z₁| < r₁`
  have h1 : ∀ z2 : ℂ, ‖z2‖ < r2 → r1 * ‖b + z2 * d‖ ≤ ‖a + z2 * c‖ := by
    intro z2 hz2
    by_contra hlt
    push Not at hlt
    have hne : b + z2 * d ≠ 0 := by
      intro h0
      rw [h0, norm_zero, mul_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg _))
    set z1 : ℂ := -(a + z2 * c) / (b + z2 * d) with hz1
    have hz1n : ‖z1‖ < r1 := by
      rw [hz1, norm_div, norm_neg, div_lt_iff₀ (norm_pos_iff.mpr hne)]
      linarith
    apply h z1 z2 hz1n hz2
    rw [hz1]
    field_simp
    ring
  have h2 : ∀ z1 : ℂ, ‖z1‖ < r1 → r2 * ‖c + z1 * d‖ ≤ ‖a + z1 * b‖ := by
    intro z1 hz1
    by_contra hlt
    push Not at hlt
    have hne : c + z1 * d ≠ 0 := by
      intro h0
      rw [h0, norm_zero, mul_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg _))
    set z2 : ℂ := -(a + z1 * b) / (c + z1 * d) with hz2
    have hz2n : ‖z2‖ < r2 := by
      rw [hz2, norm_div, norm_neg, div_lt_iff₀ (norm_pos_iff.mpr hne)]
      linarith
    apply h z1 z2 hz1 hz2n
    rw [hz2]
    field_simp
    ring
  by_contra hlt
  push Not at hlt
  have hd : 0 < ‖d‖ := by
    by_contra hd0
    push Not at hd0
    have : ‖d‖ = 0 := le_antisymm hd0 (norm_nonneg _)
    rw [this, mul_zero] at hlt
    exact absurd hlt (not_lt.mpr (norm_nonneg _))
  -- choose `t < 1` with `|a| < t r₁ r₂ |d|`
  set q : ℝ := ‖a‖ / (r1 * r2 * ‖d‖) with hq
  have hR : 0 < r1 * r2 * ‖d‖ := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hR]; exact hlt
  set t : ℝ := (1 + q) / 2 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht]; linarith
  have hqt : ‖a‖ < t * (r1 * r2 * ‖d‖) := by
    have : ‖a‖ = q * (r1 * r2 * ‖d‖) := by rw [hq]; field_simp
    rw [this]
    exact mul_lt_mul_of_pos_right (by rw [ht]; linarith) hR
  -- evaluate at `z₂ = ± t r₂` and `z₁ = ± t r₁`, and use the parallelogram law
  obtain ⟨T2, hT2⟩ : ∃ T2 : ℂ, T2 = ((t * r2 : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℂ, T1 = ((t * r1 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hs2 : ‖T2‖ = t * r2 := by
    rw [hT2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hs1 : ‖T1‖ = t * r1 := by
    rw [hT1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlt2 : t * r2 < r2 := by nlinarith
  have hlt1 : t * r1 < r1 := by nlinarith
  have e1 : r1 * ‖b + T2 * d‖ ≤ ‖a + T2 * c‖ := h1 T2 (by rw [hs2]; exact hlt2)
  have e2 : r1 * ‖b - T2 * d‖ ≤ ‖a - T2 * c‖ := by
    have := h1 (-T2) (by rw [norm_neg, hs2]; exact hlt2)
    rwa [neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  have e3 : r2 * ‖c + T1 * d‖ ≤ ‖a + T1 * b‖ := h2 T1 (by rw [hs1]; exact hlt1)
  have e4 : r2 * ‖c - T1 * d‖ ≤ ‖a - T1 * b‖ := by
    have := h2 (-T1) (by rw [norm_neg, hs1]; exact hlt1)
    rwa [neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  have p1 := parallelogram_law_with_norm ℂ b (T2 * d)
  have p2 := parallelogram_law_with_norm ℂ a (T2 * c)
  have p3 := parallelogram_law_with_norm ℂ c (T1 * d)
  have p4 := parallelogram_law_with_norm ℂ a (T1 * b)
  rw [norm_mul, hs2] at p1 p2
  rw [norm_mul, hs1] at p3 p4
  have q1 : (r1 * ‖b + T2 * d‖) ^ 2 ≤ ‖a + T2 * c‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e1 2
  have q2 : (r1 * ‖b - T2 * d‖) ^ 2 ≤ ‖a - T2 * c‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e2 2
  have q3 : (r2 * ‖c + T1 * d‖) ^ 2 ≤ ‖a + T1 * b‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e3 2
  have q4 : (r2 * ‖c - T1 * d‖) ^ 2 ≤ ‖a - T1 * b‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e4 2
  have s1 : r1 ^ 2 * (2 * (‖b‖ ^ 2 + (t * r2 * ‖d‖) ^ 2)) ≤ 2 * (‖a‖ ^ 2 + (t * r2 * ‖c‖) ^ 2) := by
    rw [← p1, ← p2]
    calc r1 ^ 2 * (‖b + T2 * d‖ ^ 2 + ‖b - T2 * d‖ ^ 2)
        = (r1 * ‖b + T2 * d‖) ^ 2 + (r1 * ‖b - T2 * d‖) ^ 2 := by ring
      _ ≤ ‖a + T2 * c‖ ^ 2 + ‖a - T2 * c‖ ^ 2 := add_le_add q1 q2
  have s2 : r2 ^ 2 * (2 * (‖c‖ ^ 2 + (t * r1 * ‖d‖) ^ 2)) ≤ 2 * (‖a‖ ^ 2 + (t * r1 * ‖b‖) ^ 2) := by
    rw [← p3, ← p4]
    calc r2 ^ 2 * (‖c + T1 * d‖ ^ 2 + ‖c - T1 * d‖ ^ 2)
        = (r2 * ‖c + T1 * d‖) ^ 2 + (r2 * ‖c - T1 * d‖) ^ 2 := by ring
      _ ≤ ‖a + T1 * b‖ ^ 2 + ‖a - T1 * b‖ ^ 2 := add_le_add q3 q4
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hint : 0 ≤ (1 - t ^ 2) * (r1 ^ 2 * ‖b‖ ^ 2 + r2 ^ 2 * ‖c‖ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr ht2) (by positivity)
  have key : (t * (r1 * r2 * ‖d‖)) ^ 2 ≤ ‖a‖ ^ 2 := by linarith [s1, s2, hint]
  have key' : t * (r1 * r2 * ‖d‖) ≤ ‖a‖ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp key
  linarith

lemma genPoly_add {k : ℕ} (φ₁ φ₂ : Tensor k) (z : Fin k → ℂ) :
    genPoly (fun x => φ₁ x + φ₂ x) z = genPoly φ₁ z + genPoly φ₂ z := by
  unfold genPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

/-- Expansion of `f_ψ` in the two contracted variables. -/
lemma genPoly_two {m : ℕ} (ψ : Tensor (m + 2)) (i : Fin (m + 1)) (j : Fin (m + 2))
    (z1 z2 : ℂ) (z : Fin m → ℂ) :
    genPoly ψ (Fin.insertNth j z2 (Fin.insertNth i z1 z)) =
      genPoly (fun x => ψ (Fin.insertNth j 0 (Fin.insertNth i 0 x))) z
        + z1 * genPoly (fun x => ψ (Fin.insertNth j 0 (Fin.insertNth i 1 x))) z
        + z2 * genPoly (fun x => ψ (Fin.insertNth j 1 (Fin.insertNth i 0 x))) z
        + z1 * z2 * genPoly (fun x => ψ (Fin.insertNth j 1 (Fin.insertNth i 1 x))) z := by
  rw [genPoly_insertNth, genPoly_insertNth]
  simp only [genPoly, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma genPoly_contract {m : ℕ} (ψ : Tensor (m + 2)) (i : Fin (m + 1)) (j : Fin (m + 2))
    (z : Fin m → ℂ) :
    genPoly (contract ψ i j) z =
      genPoly (fun x => ψ (Fin.insertNth j 0 (Fin.insertNth i 0 x))) z
        + genPoly (fun x => ψ (Fin.insertNth j 1 (Fin.insertNth i 1 x))) z := by
  rw [← genPoly_add]
  unfold contract
  simp only [Fin.sum_univ_two]

/-- The case `r_i r_j > 1` of the contraction lemma. -/
theorem part1 {m : ℕ} (r : Fin (m + 2) → ℝ) (ψ : Tensor (m + 2)) (hψ : IsLYn r ψ)
    (i : Fin (m + 1)) (j : Fin (m + 2)) (hij : i.val < j.val)
    (h : 1 < r (Fin.castSucc i) * r j) :
    IsLYn (fun k => r (j.succAbove (i.succAbove k))) (contract ψ i j) := by
  have hcj : Fin.castSucc i < j := by
    rw [Fin.lt_def, Fin.val_castSucc]
    exact hij
  have hji : j.succAbove i = Fin.castSucc i := Fin.succAbove_of_castSucc_lt j i hcj
  refine ⟨fun k => hψ.1 _, ?_⟩
  intro z hz hzero
  set a := genPoly (fun x => ψ (Fin.insertNth j 0 (Fin.insertNth i 0 x))) z
  set b := genPoly (fun x => ψ (Fin.insertNth j 0 (Fin.insertNth i 1 x))) z
  set c := genPoly (fun x => ψ (Fin.insertNth j 1 (Fin.insertNth i 0 x))) z
  set d := genPoly (fun x => ψ (Fin.insertNth j 1 (Fin.insertNth i 1 x))) z
  have hF : ∀ z1 z2 : ℂ, ‖z1‖ < r (Fin.castSucc i) → ‖z2‖ < r j →
      a + z1 * b + z2 * c + z1 * z2 * d ≠ 0 := by
    intro z1 z2 hz1 hz2
    rw [← genPoly_two]
    apply hψ.2
    intro p
    by_cases hp : p = j
    · subst hp
      rw [Fin.insertNth_apply_same]
      exact hz2
    · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hp
      rw [Fin.insertNth_apply_succAbove]
      by_cases hq : q = i
      · subst hq
        rw [Fin.insertNth_apply_same, hji]
        exact hz1
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hq
        rw [Fin.insertNth_apply_succAbove]
        exact hz k
  have ha : a ≠ 0 := by
    have := hF 0 0 (by rw [norm_zero]; exact hψ.1 _) (by rw [norm_zero]; exact hψ.1 _)
    simpa using this
  have hineq := asano (hψ.1 _) (hψ.1 _) hF
  rw [genPoly_contract] at hzero
  have hda : d = -a := by linear_combination hzero
  rw [hda, norm_neg] at hineq
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  nlinarith

/-- Shrinking a tensor: `ψ_s(x) = s^{|x|} ψ(x)`, written as a product over the support. -/
noncomputable def shrink {n : ℕ} (s : ℂ) (ψ : Tensor n) : Tensor n :=
  fun x => ψ x * ∏ a, if x a = 1 then s else 1

lemma genPoly_shrink {n : ℕ} (s : ℂ) (ψ : Tensor n) (z : Fin n → ℂ) :
    genPoly (shrink s ψ) z = genPoly ψ (fun a => s * z a) := by
  unfold genPoly shrink
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun a _ => ?_)
  split_ifs <;> ring

lemma continuous_prod_ite {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    Continuous (fun σ : ℂ => ∏ b, if P b then σ else 1) := by
  apply continuous_finsetProd
  intro b _
  by_cases hb : P b
  · simp only [hb, if_true]
    exact continuous_id
  · simp only [hb, if_false]
    exact continuous_const

end LY1

open LY1 in
theorem solution {m : ℕ} (r : Fin (m + 2) → ℝ) (ψ : Tensor (m + 2)) (hψ : IsLYn r ψ)
    (i : Fin (m + 1)) (j : Fin (m + 2)) (hij : i.val < j.val) :
    (1 < r (Fin.castSucc i) * r j →
        IsLYn (fun k => r (j.succAbove (i.succAbove k))) (contract ψ i j)) ∧
      (r (Fin.castSucc i) * r j = 1 →
        contract ψ i j = 0 ∨ IsLYn (fun k => r (j.succAbove (i.succAbove k))) (contract ψ i j)) := by
  refine ⟨part1 r ψ hψ i j hij, ?_⟩
  intro hrr
  by_cases hc : contract ψ i j = 0
  · exact Or.inl hc
  right
  -- shrink by `s_k = k/(k+1)` and pass to the limit with Hurwitz's theorem
  set s : ℕ → ℝ := fun k => (k : ℝ) / ((k : ℝ) + 1) with hs
  have hs_pos : ∀ k, 1 ≤ k → 0 < s k := by
    intro k hk
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [hs]
    positivity
  have hs_lt : ∀ k, s k < 1 := by
    intro k
    simp only [hs]
    rw [div_lt_one (by positivity)]
    linarith
  have hs_lim : Tendsto (fun k => ((s k : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h1 : Tendsto s atTop (𝓝 1) := tendsto_natCast_div_add_atTop (1 : ℝ)
    have h2 := (Complex.continuous_ofReal.tendsto 1).comp h1
    rw [Complex.ofReal_one] at h2
    exact h2
  have hLYk : ∀ k, 1 ≤ k →
      IsLYn (fun p => r (j.succAbove (i.succAbove p))) (contract (shrink (s k : ℂ) ψ) i j) := by
    intro k hk
    have hsk := hs_pos k hk
    -- the shrunk tensor has radii `r / s_k`
    have hshr : IsLYn (fun p => r p / s k) (shrink (s k : ℂ) ψ) := by
      refine ⟨fun p => div_pos (hψ.1 p) hsk, ?_⟩
      intro z hz
      rw [genPoly_shrink]
      apply hψ.2
      intro p
      have := hz p
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsk]
      rw [lt_div_iff₀ hsk] at this
      linarith
    have hprod : 1 < r (Fin.castSucc i) / s k * (r j / s k) := by
      rw [div_mul_div_comm, hrr, one_lt_div (by positivity)]
      nlinarith [hs_lt k]
    have h1 := part1 (fun p => r p / s k) (shrink (s k : ℂ) ψ) hshr i j hij hprod
    refine ⟨fun p => hψ.1 _, ?_⟩
    intro z hz
    apply h1.2
    intro p
    have hp := hz p
    have hle : r (j.succAbove (i.succAbove p)) ≤ r (j.succAbove (i.succAbove p)) / s k := by
      rw [le_div_iff₀ hsk]
      nlinarith [hψ.1 (j.succAbove (i.succAbove p)), hs_lt k]
    exact lt_of_lt_of_le hp hle
  have hlim : ∀ x, Tendsto (fun k => contract (shrink (s k : ℂ) ψ) i j x) atTop
      (𝓝 (contract ψ i j x)) := by
    intro x
    have hcont : Continuous (fun σ : ℂ => contract (shrink σ ψ) i j x) := by
      unfold contract shrink
      exact continuous_finsetSum _ (fun a _ => continuous_const.mul (continuous_prod_ite _))
    have h1 := (hcont.tendsto 1).comp hs_lim
    have h2 : contract (shrink (1 : ℂ) ψ) i j x = contract ψ i j x := by
      unfold contract shrink
      simp
    rw [h2] at h1
    exact h1
  exact lyn_of_tendsto _ (fun k => contract (shrink (s k : ℂ) ψ) i j) (contract ψ i j) hlim hLYk hc
