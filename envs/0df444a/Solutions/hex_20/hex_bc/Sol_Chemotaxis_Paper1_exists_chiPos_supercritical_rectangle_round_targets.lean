-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_chiPos_supercritical_rectangle_round_targets
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:19:14.043608+00:00
-- url     : https://prove2.me/submissions/43ffb44d-001c-48ad-aad5-3aa33aebd150

import Definitions.hex_84.hex_db.Def_Chemotaxis_Paper1_WholeLineChiPosSupercriticalRectangle
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosFloorGap_continuous (p : CMParams) (M : ℝ) :
    Continuous (chiPosFloorGap p M) := by
  have hα : Continuous (fun x : ℝ => x ^ p.α) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hα)
  have hm : Continuous (fun x : ℝ => x ^ (p.m - 1)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr p.hm)
  have hγ : Continuous (fun x : ℝ => x ^ p.γ) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hγ)
  unfold chiPosFloorGap
  exact (continuous_const.sub hα).sub
    (continuous_const.mul (hm.mul (continuous_const.sub hγ)))
theorem chiPosCeilingGap_continuous (p : CMParams) (ell : ℝ) :
    Continuous (chiPosCeilingGap p ell) := by
  have hα : Continuous (fun x : ℝ => x ^ p.α) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hα)
  have hm : Continuous (fun x : ℝ => x ^ (p.m - 1)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr p.hm)
  have hγ : Continuous (fun x : ℝ => x ^ p.γ) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hγ)
  unfold chiPosCeilingGap
  exact (hα.sub continuous_const).sub
    (continuous_const.mul (hm.mul (hγ.sub continuous_const)))
/-- For a continuous strictly decreasing function which crosses zero on an
interval, choose two ordered points on the positive side of the root; the
first residual is at most the prescribed error. -/
theorem exists_two_floor_targets
    {f : ℝ → ℝ} {lo hi δ : ℝ}
    (hlohi : lo < hi) (hδ : 0 < δ)
    (hcont : ContinuousOn f (Set.Icc lo hi))
    (_hanti : StrictAntiOn f (Set.Icc lo hi))
    (hlo : 0 < f lo) (hhi : f hi ≤ 0) :
    ∃ L Lraw, lo < L ∧ L < Lraw ∧ Lraw ≤ hi ∧
      0 < f Lraw ∧ f L ≤ δ := by
  let eta : ℝ := min (f lo / 2) (δ / 2)
  have heta : 0 < eta := lt_min (half_pos hlo) (half_pos hδ)
  have heta_lo : eta < f lo :=
    (min_le_left (f lo / 2) (δ / 2)).trans_lt (half_lt_self hlo)
  have heta_delta : eta ≤ δ := by
    calc eta ≤ δ / 2 := min_le_right _ _
      _ ≤ δ := by linarith
  have heta_mem : eta ∈ Set.Icc (f hi) (f lo) :=
    ⟨hhi.trans heta.le, heta_lo.le⟩
  rcases (intermediate_value_Icc' hlohi.le hcont) heta_mem with
    ⟨L, hLmem, hLval⟩
  have hloL : lo < L := by
    rcases hLmem.1.eq_or_lt with hEq | hlt
    · subst L
      linarith [hLval]
    · exact hlt
  have hcontL : ContinuousOn f (Set.Icc L hi) :=
    hcont.mono (by
      intro x hx
      exact ⟨hLmem.1.trans hx.1, hx.2⟩)
  have heta2_mem : eta / 2 ∈ Set.Icc (f hi) (f L) := by
    rw [hLval]
    exact ⟨hhi.trans (half_pos heta).le, (half_le_self heta.le)⟩
  rcases (intermediate_value_Icc' hLmem.2 hcontL) heta2_mem with
    ⟨Lraw, hLrawmem, hLrawval⟩
  have hLLraw : L < Lraw := by
    rcases hLrawmem.1.eq_or_lt with hEq | hlt
    · subst Lraw
      linarith [hLrawval, hLval]
    · exact hlt
  refine ⟨L, Lraw, hloL, hLLraw, hLrawmem.2, ?_, ?_⟩
  · rw [hLrawval]
    exact half_pos heta
  · rw [hLval]
    exact heta_delta
/-- Increasing counterpart of `exists_two_floor_targets`. -/
theorem exists_two_ceiling_targets
    {f : ℝ → ℝ} {lo hi δ : ℝ}
    (hlohi : lo < hi) (hδ : 0 < δ)
    (hcont : ContinuousOn f (Set.Icc lo hi))
    (_hmono : StrictMonoOn f (Set.Icc lo hi))
    (hlo : f lo ≤ 0) (hhi : 0 < f hi) :
    ∃ Araw A, lo ≤ Araw ∧ Araw < A ∧ A < hi ∧
      0 < f Araw ∧ f A ≤ δ := by
  let eta : ℝ := min (f hi / 2) (δ / 2)
  have heta : 0 < eta := lt_min (half_pos hhi) (half_pos hδ)
  have heta_hi : eta < f hi :=
    (min_le_left (f hi / 2) (δ / 2)).trans_lt (half_lt_self hhi)
  have heta_delta : eta ≤ δ := by
    calc eta ≤ δ / 2 := min_le_right _ _
      _ ≤ δ := by linarith
  have heta_mem : eta ∈ Set.Icc (f lo) (f hi) :=
    ⟨hlo.trans heta.le, heta_hi.le⟩
  rcases (intermediate_value_Icc hlohi.le hcont) heta_mem with
    ⟨A, hAmem, hAval⟩
  have hAhi : A < hi := by
    rcases hAmem.2.eq_or_lt with hEq | hlt
    · subst A
      linarith [hAval]
    · exact hlt
  have hcontA : ContinuousOn f (Set.Icc lo A) :=
    hcont.mono (by
      intro x hx
      exact ⟨hx.1, hx.2.trans hAmem.2⟩)
  have heta2_mem : eta / 2 ∈ Set.Icc (f lo) (f A) := by
    rw [hAval]
    exact ⟨hlo.trans (half_pos heta).le, half_le_self heta.le⟩
  rcases (intermediate_value_Icc hAmem.1 hcontA) heta2_mem with
    ⟨Araw, hArawmem, hArawval⟩
  have hArawA : Araw < A := by
    rcases hArawmem.2.eq_or_lt with hEq | hlt
    · subst Araw
      linarith [hArawval, hAval]
    · exact hlt
  refine ⟨Araw, A, hArawmem.1, hArawA, hAhi, ?_, ?_⟩
  · rw [hArawval]
    exact half_pos heta
  · rw [hAval]
    exact heta_delta
theorem chiPosFloorGap_le_iff_target_inequality
    {p : CMParams} {M L δ : ℝ} :
    chiPosFloorGap p M L ≤ δ ↔
      1 - L ^ p.α ≤
        p.χ * (L ^ (p.m - 1) * (M ^ p.γ - L ^ p.γ)) + δ := by
  unfold chiPosFloorGap
  constructor <;> intro h <;> linarith
theorem chiPosCeilingGap_le_iff_target_inequality
    {p : CMParams} {ell A δ : ℝ} :
    chiPosCeilingGap p ell A ≤ δ ↔
      A ^ p.α - 1 ≤
        p.χ * (A ^ (p.m - 1) * (A ^ p.γ - ell ^ p.γ)) + δ := by
  unfold chiPosCeilingGap
  constructor <;> intro h <;> linarith
/-- Lowering the resolver ceiling can only increase the floor residual. -/
theorem chiPosFloorGap_anti_resolver_ceiling
    {p : CMParams} {x M' M : ℝ}
    (hχ0 : 0 ≤ p.χ) (hx : 0 ≤ x) (hM' : 0 ≤ M') (hM'M : M' ≤ M) :
    chiPosFloorGap p M x ≤ chiPosFloorGap p M' x := by
  have hm1 : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hMpow : M' ^ p.γ ≤ M ^ p.γ :=
    Real.rpow_le_rpow hM' hM'M (zero_le_one.trans p.hγ)
  have hxpow : 0 ≤ x ^ (p.m - 1) := Real.rpow_nonneg hx _
  unfold chiPosFloorGap
  have hprod :
      x ^ (p.m - 1) * (M' ^ p.γ - x ^ p.γ) ≤
        x ^ (p.m - 1) * (M ^ p.γ - x ^ p.γ) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hMpow _) hxpow
  nlinarith [mul_le_mul_of_nonneg_left hprod hχ0]
/-- Raising the resolver floor can only increase the ceiling residual. -/
theorem chiPosCeilingGap_mono_resolver_floor
    {p : CMParams} {ell ell' x : ℝ}
    (hχ0 : 0 ≤ p.χ) (hell : 0 ≤ ell) (hellell' : ell ≤ ell')
    (hx : 0 ≤ x) :
    chiPosCeilingGap p ell x ≤ chiPosCeilingGap p ell' x := by
  have hellpow : ell ^ p.γ ≤ ell' ^ p.γ :=
    Real.rpow_le_rpow hell hellell' (zero_le_one.trans p.hγ)
  have hxpow : 0 ≤ x ^ (p.m - 1) := Real.rpow_nonneg hx _
  unfold chiPosCeilingGap
  have hprod :
      x ^ (p.m - 1) * (x ^ p.γ - ell' ^ p.γ) ≤
        x ^ (p.m - 1) * (x ^ p.γ - ell ^ p.γ) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hellpow _) hxpow
  nlinarith [mul_le_mul_of_nonneg_left hprod hχ0]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real Function
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosSupercriticalQ_pos (p : CMParams) :
    0 < chiPosSupercriticalQ p := by
  unfold chiPosSupercriticalQ
  linarith [p.hm, p.hγ]
theorem chiPosSupercriticalD_pos
    {p : CMParams} (hsuper : p.m + p.γ - 1 < p.α) :
    0 < chiPosSupercriticalD p := by
  unfold chiPosSupercriticalD chiPosSupercriticalQ
  linarith
theorem chiPosSupercriticalFloorThreshold_pos
    {p : CMParams} (hχ : 0 < p.χ) :
    0 < chiPosSupercriticalFloorThreshold p := by
  unfold chiPosSupercriticalFloorThreshold
  have hq := chiPosSupercriticalQ_pos p
  have hα : 0 < p.α := zero_lt_one.trans_le p.hα
  exact Real.rpow_pos_of_pos (div_pos (mul_pos hχ hq) hα)
    (1 / chiPosSupercriticalD p)
theorem chiPosSupercriticalFloorThreshold_rpow_d
    {p : CMParams} (hχ : 0 < p.χ)
    (hsuper : p.m + p.γ - 1 < p.α) :
    chiPosSupercriticalFloorThreshold p ^ chiPosSupercriticalD p =
      p.χ * chiPosSupercriticalQ p / p.α := by
  have hbase : 0 ≤ p.χ * chiPosSupercriticalQ p / p.α := by
    exact div_nonneg (mul_nonneg hχ.le (chiPosSupercriticalQ_pos p).le)
      (zero_le_one.trans p.hα)
  have hd := chiPosSupercriticalD_pos hsuper
  unfold chiPosSupercriticalFloorThreshold
  rw [one_div, Real.rpow_inv_rpow hbase hd.ne']
theorem chiPosSupercriticalFloorThreshold_lt_one
    {p : CMParams} (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α) :
    chiPosSupercriticalFloorThreshold p < 1 := by
  have hq : 0 < chiPosSupercriticalQ p := chiPosSupercriticalQ_pos p
  have hα : 0 < p.α := zero_lt_one.trans_le p.hα
  have hqα : chiPosSupercriticalQ p < p.α := by
    simpa [chiPosSupercriticalQ] using hsuper
  have hbase0 : 0 ≤ p.χ * chiPosSupercriticalQ p / p.α := by
    positivity
  have hbaseχ : p.χ * chiPosSupercriticalQ p / p.α < p.χ := by
    rw [div_lt_iff₀ hα]
    nlinarith
  have hbase1 : p.χ * chiPosSupercriticalQ p / p.α < 1 :=
    hbaseχ.trans (by linarith)
  exact Real.rpow_lt_one hbase0 hbase1
    (one_div_pos.mpr (chiPosSupercriticalD_pos hsuper))
/-- General expansion of the floor residual into the three relevant powers. -/
theorem chiPosFloorGap_supercritical_expansion
    (p : CMParams) {M x : ℝ} (hx : 0 < x) :
    chiPosFloorGap p M x =
      1 - x ^ p.α - p.χ * M ^ p.γ * x ^ (p.m - 1) +
        p.χ * x ^ chiPosSupercriticalQ p := by
  have hpow : x ^ (p.m - 1) * x ^ p.γ =
      x ^ chiPosSupercriticalQ p := by
    rw [← Real.rpow_add hx]
    congr 1
    unfold chiPosSupercriticalQ
    ring
  unfold chiPosFloorGap
  rw [mul_sub, hpow]
  ring
/-- General expansion of the ceiling residual into the three relevant powers. -/
theorem chiPosCeilingGap_supercritical_expansion
    (p : CMParams) {ell x : ℝ} (hx : 0 < x) :
    chiPosCeilingGap p ell x =
      x ^ p.α - 1 - p.χ * x ^ chiPosSupercriticalQ p +
        p.χ * ell ^ p.γ * x ^ (p.m - 1) := by
  have hpow : x ^ (p.m - 1) * x ^ p.γ =
      x ^ chiPosSupercriticalQ p := by
    rw [← Real.rpow_add hx]
    congr 1
    unfold chiPosSupercriticalQ
    ring
  unfold chiPosCeilingGap
  rw [mul_sub, hpow]
  ring
/-- The sharp equilibrium height bound makes the below-threshold floor
reserve positive. -/
theorem chiPosSupercriticalFloorReserve_pos
    {p : CMParams} (hχ0 : 0 ≤ p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M : ℝ} (hM1 : 1 ≤ M) (hMα : M ^ p.α < 2) :
    0 < chiPosSupercriticalFloorReserve p M := by
  have hγα : p.γ ≤ p.α := by
    linarith [p.hm]
  have hMγα : M ^ p.γ ≤ M ^ p.α :=
    Real.rpow_le_rpow_of_exponent_le hM1 hγα
  unfold chiPosSupercriticalFloorReserve
  nlinarith [mul_nonneg hχ0 (Real.rpow_nonneg (zero_le_one.trans hM1) p.γ)]
/-- Below the monotonicity threshold the floor residual is strictly larger
than its reserve. -/
theorem chiPosSupercriticalFloorReserve_lt_gap
    {p : CMParams} (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M x : ℝ} (hM0 : 0 ≤ M) (hx : 0 < x)
    (hxθ : x ≤ chiPosSupercriticalFloorThreshold p) :
    chiPosSupercriticalFloorReserve p M < chiPosFloorGap p M x := by
  let q : ℝ := chiPosSupercriticalQ p
  let d : ℝ := chiPosSupercriticalD p
  let θ : ℝ := chiPosSupercriticalFloorThreshold p
  have hθ1 : θ < 1 := by
    exact chiPosSupercriticalFloorThreshold_lt_one hχ hχhalf hsuper
  have hx1 : x < 1 := hxθ.trans_lt hθ1
  have hs0 : (0 : ℝ) ≤ p.m - 1 := sub_nonneg.mpr p.hm
  have hxs1 : x ^ (p.m - 1) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hx.le hx1.le hs0
  have hd : 0 < d := chiPosSupercriticalD_pos hsuper
  have hxdθ : x ^ d ≤ θ ^ d :=
    Real.rpow_le_rpow hx.le hxθ hd.le
  have hθd : θ ^ d = p.χ * q / p.α := by
    simpa [θ, d, q] using
      chiPosSupercriticalFloorThreshold_rpow_d hχ hsuper
  have hqα : q < p.α := by
    simpa [q, chiPosSupercriticalQ] using hsuper
  have hα : 0 < p.α := zero_lt_one.trans_le p.hα
  have hθdχ : θ ^ d < p.χ := by
    rw [hθd, div_lt_iff₀ hα]
    nlinarith
  have hxdχ : x ^ d < p.χ := hxdθ.trans_lt hθdχ
  have hq0 : 0 < q := by simpa [q] using chiPosSupercriticalQ_pos p
  have hxq : 0 < x ^ q := Real.rpow_pos_of_pos hx q
  have hMγ : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM0 p.γ
  have hsplit : x ^ p.α = x ^ q * x ^ d := by
    rw [← Real.rpow_add hx]
    congr 1
    dsimp [q, d]
    unfold chiPosSupercriticalD
    ring
  rw [chiPosFloorGap_supercritical_expansion p hx]
  unfold chiPosSupercriticalFloorReserve
  change 1 - p.χ * M ^ p.γ <
    1 - x ^ p.α - p.χ * M ^ p.γ * x ^ (p.m - 1) + p.χ * x ^ q
  rw [hsplit]
  have hreserveTerm :
      0 ≤ p.χ * M ^ p.γ * (1 - x ^ (p.m - 1)) := by
    exact mul_nonneg
      (mul_nonneg hχ.le (Real.rpow_nonneg hM0 p.γ))
      (sub_nonneg.mpr hxs1)
  have hpowerTerm : 0 < x ^ q * (p.χ - x ^ d) := by
    exact mul_pos hxq (sub_pos.mpr hxdχ)
  nlinarith
/-- Derivative of the supercritical floor residual at a positive point. -/
theorem chiPosFloorGap_hasDerivAt_supercritical
    (p : CMParams) (M : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (chiPosFloorGap p M)
      (-p.α * x ^ (p.α - 1) -
          p.χ * M ^ p.γ * (p.m - 1) * x ^ (p.m - 2) +
        p.χ * chiPosSupercriticalQ p *
          x ^ (chiPosSupercriticalQ p - 1)) x := by
  have hα : HasDerivAt (fun y : ℝ => y ^ p.α)
      (p.α * x ^ (p.α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hm : HasDerivAt (fun y : ℝ => y ^ (p.m - 1))
      ((p.m - 1) * x ^ (p.m - 2)) x := by
    refine (Real.hasDerivAt_rpow_const
      (x := x) (p := p.m - 1) (Or.inl hx.ne')).congr_deriv ?_
    ring_nf
  have hq : HasDerivAt (fun y : ℝ => y ^ chiPosSupercriticalQ p)
      (chiPosSupercriticalQ p *
        x ^ (chiPosSupercriticalQ p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  let f : ℝ → ℝ := fun y =>
    1 - y ^ p.α - p.χ * M ^ p.γ * y ^ (p.m - 1) +
      p.χ * y ^ chiPosSupercriticalQ p
  have hf : HasDerivAt f
      (-p.α * x ^ (p.α - 1) -
          p.χ * M ^ p.γ * (p.m - 1) * x ^ (p.m - 2) +
        p.χ * chiPosSupercriticalQ p *
          x ^ (chiPosSupercriticalQ p - 1)) x := by
    dsimp [f]
    refine ((((hasDerivAt_const x (1 : ℝ)).sub hα).sub
      (hm.const_mul (p.χ * M ^ p.γ))).add (hq.const_mul p.χ)).congr_deriv ?_
    ring
  have heq : chiPosFloorGap p M =ᶠ[nhds x] f := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact chiPosFloorGap_supercritical_expansion p hy
  exact hf.congr_of_eventuallyEq heq
/-- Derivative of the supercritical ceiling residual at a positive point. -/
theorem chiPosCeilingGap_hasDerivAt_supercritical
    (p : CMParams) (ell : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (chiPosCeilingGap p ell)
      (p.α * x ^ (p.α - 1) -
          p.χ * chiPosSupercriticalQ p *
            x ^ (chiPosSupercriticalQ p - 1) +
        p.χ * ell ^ p.γ * (p.m - 1) * x ^ (p.m - 2)) x := by
  have hα : HasDerivAt (fun y : ℝ => y ^ p.α)
      (p.α * x ^ (p.α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hm : HasDerivAt (fun y : ℝ => y ^ (p.m - 1))
      ((p.m - 1) * x ^ (p.m - 2)) x := by
    refine (Real.hasDerivAt_rpow_const
      (x := x) (p := p.m - 1) (Or.inl hx.ne')).congr_deriv ?_
    ring_nf
  have hq : HasDerivAt (fun y : ℝ => y ^ chiPosSupercriticalQ p)
      (chiPosSupercriticalQ p *
        x ^ (chiPosSupercriticalQ p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  let f : ℝ → ℝ := fun y =>
    y ^ p.α - 1 - p.χ * y ^ chiPosSupercriticalQ p +
      p.χ * ell ^ p.γ * y ^ (p.m - 1)
  have hf : HasDerivAt f
      (p.α * x ^ (p.α - 1) -
          p.χ * chiPosSupercriticalQ p *
            x ^ (chiPosSupercriticalQ p - 1) +
        p.χ * ell ^ p.γ * (p.m - 1) * x ^ (p.m - 2)) x := by
    dsimp [f]
    refine (((hα.sub_const 1).sub (hq.const_mul p.χ)).add
      (hm.const_mul (p.χ * ell ^ p.γ))).congr_deriv ?_
    ring
  have heq : chiPosCeilingGap p ell =ᶠ[nhds x] f := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact chiPosCeilingGap_supercritical_expansion p hy
  exact hf.congr_of_eventuallyEq heq
/-- Above the explicit threshold the floor residual is strictly decreasing. -/
theorem chiPosFloorGap_strictAntiOn_threshold_one
    {p : CMParams} (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    {M : ℝ} (hM0 : 0 ≤ M) :
    StrictAntiOn (chiPosFloorGap p M)
      (Set.Icc (chiPosSupercriticalFloorThreshold p) 1) := by
  have _ := hχhalf
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (chiPosFloorGap_continuous p M).continuousOn
  intro x hxint
  rw [interior_Icc] at hxint
  let q : ℝ := chiPosSupercriticalQ p
  let d : ℝ := chiPosSupercriticalD p
  let θ : ℝ := chiPosSupercriticalFloorThreshold p
  have hθ0 : 0 < θ := by
    simpa [θ] using chiPosSupercriticalFloorThreshold_pos hχ
  have hx0 : 0 < x := hθ0.trans hxint.1
  have hd : 0 < d := chiPosSupercriticalD_pos hsuper
  have hθd : θ ^ d = p.χ * q / p.α := by
    simpa [θ, d, q] using
      chiPosSupercriticalFloorThreshold_rpow_d hχ hsuper
  have hxd : θ ^ d < x ^ d :=
    Real.rpow_lt_rpow hθ0.le hxint.1 hd
  have hα : 0 < p.α := zero_lt_one.trans_le p.hα
  have hcoef : p.χ * q < p.α * x ^ d := by
    rw [hθd] at hxd
    have := mul_lt_mul_of_pos_left hxd hα
    field_simp at this
    exact this
  have hxq : 0 < x ^ (q - 1) := Real.rpow_pos_of_pos hx0 _
  have hlead :
      p.χ * q * x ^ (q - 1) < p.α * x ^ (p.α - 1) := by
    have hmul := mul_lt_mul_of_pos_right hcoef hxq
    have hsplit : x ^ (p.α - 1) = x ^ (q - 1) * x ^ d := by
      rw [← Real.rpow_add hx0]
      congr 1
      dsimp [q, d]
      unfold chiPosSupercriticalD
      ring
    rw [hsplit]
    nlinarith
  have htail :
      0 ≤ p.χ * M ^ p.γ * (p.m - 1) * x ^ (p.m - 2) := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hχ.le (Real.rpow_nonneg hM0 p.γ))
        (sub_nonneg.mpr p.hm))
      (Real.rpow_nonneg hx0.le _)
  rw [(chiPosFloorGap_hasDerivAt_supercritical p M hx0).deriv]
  change -p.α * x ^ (p.α - 1) -
      p.χ * M ^ p.γ * (p.m - 1) * x ^ (p.m - 2) +
    p.χ * q * x ^ (q - 1) < 0
  linarith
/-- On and above one the supercritical ceiling residual is strictly
increasing. -/
theorem chiPosCeilingGap_strictMonoOn_Ici_one
    {p : CMParams} (hχ0 : 0 ≤ p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    {ell : ℝ} (hell0 : 0 ≤ ell) :
    StrictMonoOn (chiPosCeilingGap p ell) (Set.Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    (chiPosCeilingGap_continuous p ell).continuousOn
  intro x hxint
  rw [interior_Ici] at hxint
  let q : ℝ := chiPosSupercriticalQ p
  let d : ℝ := chiPosSupercriticalD p
  have hx0 : 0 < x := zero_lt_one.trans hxint
  have hd : 0 < d := chiPosSupercriticalD_pos hsuper
  have hxd1 : 1 < x ^ d := Real.one_lt_rpow hxint hd
  have hq : 0 < q := by simpa [q] using chiPosSupercriticalQ_pos p
  have hqα : q < p.α := by simpa [q, chiPosSupercriticalQ] using hsuper
  have hχ1 : p.χ < 1 := by linarith
  have hcoef : p.χ * q < p.α * x ^ d := by
    have hχq : p.χ * q < q := by nlinarith
    have hαpos : 0 < p.α := zero_lt_one.trans_le p.hα
    nlinarith
  have hxq : 0 < x ^ (q - 1) := Real.rpow_pos_of_pos hx0 _
  have hlead :
      p.χ * q * x ^ (q - 1) < p.α * x ^ (p.α - 1) := by
    have hmul := mul_lt_mul_of_pos_right hcoef hxq
    have hsplit : x ^ (p.α - 1) = x ^ (q - 1) * x ^ d := by
      rw [← Real.rpow_add hx0]
      congr 1
      dsimp [q, d]
      unfold chiPosSupercriticalD
      ring
    rw [hsplit]
    nlinarith
  have htail :
      0 ≤ p.χ * ell ^ p.γ * (p.m - 1) * x ^ (p.m - 2) := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hχ0 (Real.rpow_nonneg hell0 p.γ))
        (sub_nonneg.mpr p.hm))
      (Real.rpow_nonneg hx0.le _)
  rw [(chiPosCeilingGap_hasDerivAt_supercritical p ell hx0).deriv]
  change 0 < p.α * x ^ (p.α - 1) -
      p.χ * q * x ^ (q - 1) +
    p.χ * ell ^ p.γ * (p.m - 1) * x ^ (p.m - 2)
  linarith
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Set Real Function
open Chemotaxis

theorem solution
    {p : CMParams} (hχ : 0 < p.χ) (hχhalf : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    {ell M δ : ℝ}
    (hell : 0 < ell) (hell1 : ell < 1) (h1M : 1 < M)
    (hMα : M ^ p.α < 2)
    (hfloorMargin : 0 < chiPosFloorGap p M ell)
    (hceilingMargin : 0 < chiPosCeilingGap p ell M)
    (hδ : 0 < δ) :
    Nonempty (ChiPosSupercriticalRectangleRoundTargets p ell M δ) := by
  let θ : ℝ := chiPosSupercriticalFloorThreshold p
  let reserve : ℝ := chiPosSupercriticalFloorReserve p M
  let lo : ℝ := max ell θ
  let δ' : ℝ := min δ (reserve / 2)
  have hθ0 : 0 < θ := by
    simpa [θ] using chiPosSupercriticalFloorThreshold_pos hχ
  have hθ1 : θ < 1 := by
    simpa [θ] using
      chiPosSupercriticalFloorThreshold_lt_one hχ hχhalf hsuper
  have hreserve : 0 < reserve := by
    dsimp [reserve]
    exact chiPosSupercriticalFloorReserve_pos hχ.le hχhalf hsuper h1M.le hMα
  have hlo1 : lo < 1 := by
    dsimp [lo]
    exact max_lt hell1 hθ1
  have hδ' : 0 < δ' := by
    dsimp [δ']
    exact lt_min hδ (half_pos hreserve)
  have hloMargin : 0 < chiPosFloorGap p M lo := by
    rcases le_total ell θ with hellθ | hθell
    · rw [show lo = θ by simp [lo, max_eq_right hellθ]]
      exact hreserve.trans
        (chiPosSupercriticalFloorReserve_lt_gap hχ hχhalf hsuper
          (zero_le_one.trans h1M.le) hθ0 le_rfl)
    · rw [show lo = ell by simp [lo, max_eq_left hθell]]
      exact hfloorMargin
  have hfloorAtOne : chiPosFloorGap p M 1 ≤ 0 := by
    have hMγ : (1 : ℝ) ≤ M ^ p.γ :=
      Real.one_le_rpow h1M.le (zero_le_one.trans p.hγ)
    unfold chiPosFloorGap
    simp only [Real.one_rpow]
    nlinarith
  have hfloorAnti : StrictAntiOn (chiPosFloorGap p M) (Set.Icc lo 1) :=
    (chiPosFloorGap_strictAntiOn_threshold_one hχ hχhalf hsuper
      (zero_le_one.trans h1M.le)).mono (by
        intro x hx
        exact ⟨(le_max_right ell θ).trans hx.1, hx.2⟩)
  rcases exists_two_floor_targets hlo1 hδ'
      (chiPosFloorGap_continuous p M).continuousOn hfloorAnti
      hloMargin hfloorAtOne with
    ⟨L, Lraw, hloL, hLLraw, hLraw1, hfloorRaw, hfloorLδ'⟩
  have hellL : ell < L :=
    (le_max_left ell θ).trans_lt hloL
  have hθL : θ < L :=
    (le_max_right ell θ).trans_lt hloL
  have hfloorLδ : chiPosFloorGap p M L ≤ δ :=
    hfloorLδ'.trans (min_le_left δ (reserve / 2))
  have hrawL : chiPosFloorGap p M Lraw < chiPosFloorGap p M L :=
    hfloorAnti
      ⟨hloL.le, (hLLraw.trans_le hLraw1).le⟩
      ⟨(hloL.trans hLLraw).le, hLraw1⟩ hLLraw
  have hrawReserve : chiPosFloorGap p M Lraw < reserve := by
    calc
      chiPosFloorGap p M Lraw < chiPosFloorGap p M L := hrawL
      _ ≤ δ' := hfloorLδ'
      _ ≤ reserve / 2 := min_le_right δ (reserve / 2)
      _ < reserve := half_lt_self hreserve
  have hLpos : 0 < L := hell.trans hellL
  have hL1 : L < 1 := hLLraw.trans_le hLraw1
  have hceilMarginL : 0 < chiPosCeilingGap p L M :=
    hceilingMargin.trans_le
      (chiPosCeilingGap_mono_resolver_floor hχ.le hell.le hellL.le
        (zero_le_one.trans h1M.le))
  have hceilingAtOne : chiPosCeilingGap p L 1 ≤ 0 := by
    have hLγ : L ^ p.γ < 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_lt_rpow hLpos.le hL1 (zero_lt_one.trans_le p.hγ)
    rw [chiPosCeilingGap_supercritical_expansion p zero_lt_one]
    simp only [Real.one_rpow]
    nlinarith
  have hceilingMono :
      StrictMonoOn (chiPosCeilingGap p L) (Set.Icc 1 M) :=
    (chiPosCeilingGap_strictMonoOn_Ici_one hχ.le hχhalf hsuper hLpos.le).mono
      Set.Icc_subset_Ici_self
  rcases exists_two_ceiling_targets h1M hδ
      (chiPosCeilingGap_continuous p L).continuousOn hceilingMono
      hceilingAtOne hceilMarginL with
    ⟨Araw, A, h1Araw, hArawA, hAM, hceilRaw, hceilAδ⟩
  have hfloorAtL : 0 < chiPosFloorGap p M L := hfloorRaw.trans hrawL
  have hA0 : 0 ≤ A := zero_le_one.trans (h1Araw.trans hArawA.le)
  have hnextFloor : 0 < chiPosFloorGap p A L :=
    hfloorAtL.trans_le
      (chiPosFloorGap_anti_resolver_ceiling hχ.le hLpos.le hA0 hAM.le)
  have hnextCeiling : 0 < chiPosCeilingGap p L A := by
    have hArawmem : Araw ∈ Set.Icc (1 : ℝ) M :=
      ⟨h1Araw, (hArawA.trans hAM).le⟩
    have hAmem : A ∈ Set.Icc (1 : ℝ) M :=
      ⟨h1Araw.trans hArawA.le, hAM.le⟩
    exact hceilRaw.trans (hceilingMono hArawmem hAmem hArawA)
  exact ⟨
    { toChiPosRectangleRoundTargets :=
        { L := L
          Lraw := Lraw
          Araw := Araw
          A := A
          ell_lt_L := hellL
          L_lt_Lraw := hLLraw
          Lraw_le_one := hLraw1
          one_le_Araw := h1Araw
          Araw_lt_A := hArawA
          A_lt_M := hAM
          floor_raw_margin := hfloorRaw
          floor_delta :=
            chiPosFloorGap_le_iff_target_inequality.mp hfloorLδ
          ceiling_raw_margin := hceilRaw
          ceiling_delta :=
            chiPosCeilingGap_le_iff_target_inequality.mp hceilAδ
          next_floor_margin := hnextFloor
          next_ceiling_margin := hnextCeiling }
      threshold_lt_L := hθL
      floor_raw_margin_lt_reserve := hrawReserve }⟩
