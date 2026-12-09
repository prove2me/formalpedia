-- Prove2me | solution 1 for Helfgott.zetadatum_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T14:43:01.075379+00:00
-- url     : https://prove2.me/submissions/fb133774-5d3e-43a1-bae5-c2997e76c17e

import Mathlib
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.BorelCaratheodory
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Definitions.hex_7b.hex_bf.Def_Helfgott_Datum
import Theorems.hex_c5.hex_ff.Thm_Helfgott_zetaF_func_eq_book
import Theorems.hex_8c.hex_86.Thm_Helfgott_zetaF_growth_right_book
import Theorems.hex_82.hex_5a.Thm_Helfgott_polyDatum_zeta12_book

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Topology
open Helfgott

theorem zetaF_of_ne_fact {s : ℂ} (hs : s ≠ 1) : zetaF s = (s - 1) * riemannZeta s :=
  zetaF_func_eq_book.2.2.2.2.2 s hs

theorem differentiable_zetaF_fact : Differentiable ℂ zetaF := zetaF_func_eq_book.2.1

theorem growth_right_fact {s : ℂ} (hs : 0 < s.re) : ‖zetaF s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re :=
  zetaF_growth_right_book (s := s) hs

theorem center_ge_fact (T : ℝ) : 0.355 ≤ ‖zetaF (2 + T * I)‖ :=
  polyDatum_zeta12_book.center_ge T

variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

noncomputable abbrev divB (f : ℂ → ℂ) (c : ℂ) (R : ℝ) := MeromorphicOn.divisor f (closedBall c R)

theorem divB_finite (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : (divB f c R).support.Finite :=
  (divB f c R).finiteSupport (isCompact_closedBall c R)

/-- The zeros of `f` in `‖u − c‖ < r` among those in `closedBall c R`. -/
noncomputable def zerosIn (f : ℂ → ℂ) (c : ℂ) (R r : ℝ) : Finset ℂ :=
  (divB_finite f c R).toFinset.filter fun u => ‖u - c‖ < r

theorem preperfect_closedBall (hR : 0 < R) : Preperfect (closedBall c R) := by
  rw [← closure_ball c hR.ne']
  exact (isOpen_ball.preperfect).perfect_closure.acc

/-- **Factorization**: `f = (Π_{(abs (u − c)) < R/2} (z − u)^{m_u}) · g` on `closedBall c R`, `g` analytic
there and zero-free on `ball c (R/2)`. -/
theorem factor_ball (hf : Differentiable ℂ f) (hfc : f c ≠ 0) (hR : 0 < R) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c R) ∧ (∀ z ∈ ball c (R / 2), g z ≠ 0) ∧
      ∀ z ∈ closedBall c R,
        f z = (∏ u ∈ zerosIn f c R (R / 2), (z - u) ^ (divB f c R u).toNat) * g z := by
  have hfa : AnalyticOnNhd ℂ f (closedBall c R) := fun z _ => hf.analyticAt z
  have hfa' : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hc0 : analyticOrderAt f c ≠ ⊤ := by
    rw [(hf.analyticAt c).analyticOrderAt_eq_zero.2 hfc]; simp
  have h₂f : ∀ u : closedBall c R, meromorphicOrderAt f u ≠ ⊤ := fun u => by
    rw [(hf.analyticAt u).meromorphicOrderAt_eq]
    have := hfa'.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c)
      (mem_univ (u : ℂ)) hc0
    intro h
    apply this
    cases hk : analyticOrderAt f u <;> simp_all
  obtain ⟨g, hg, hg0, hfg⟩ := hfa.meromorphicOn.extract_zeros_poles h₂f (divB_finite f c R)
  set D := divB f c R with hD
  set S := (divB_finite f c R).toFinset with hS
  have hDnn : ∀ u, 0 ≤ D u := fun u => (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa) u
  -- the factorized rational function as a finite product
  have hP : ∀ z, (∏ᶠ u, (· - u) ^ D u) z = ∏ u ∈ S, (z - u) ^ (D u).toNat := by
    intro z
    rw [Function.FactorizedRational.finprod_eq_fun (divB_finite f c R)]
    simp only
    rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
    · refine Finset.prod_congr rfl fun u _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hDnn u)]
    · intro u hu
      rw [Function.mem_mulSupport] at hu
      simp only [hS, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0; apply hu; rw [h0, zpow_zero]
  -- genuine equality on the closed ball
  have heq : ∀ z ∈ closedBall c R, f z = (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z := by
    intro z hz
    have hPa : AnalyticAt ℂ (fun z => (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z) z := by
      refine AnalyticAt.mul ?_ (hg z hz)
      exact Finset.analyticAt_fun_prod _ fun u _ => ((analyticAt_id.sub analyticAt_const).pow _)
    have hfg' : f =ᶠ[codiscreteWithin (closedBall c R)]
        (fun z => (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z) := by
      refine hfg.trans (Filter.Eventually.of_forall fun w => ?_)
      simp only [Pi.smul_apply', smul_eq_mul]
      rw [hP w]
    have h := (hf.analyticAt z).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      hPa.meromorphicAt hz (preperfect_closedBall hR) hfg'
    exact tendsto_nhds_unique ((hf.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      (hPa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr' h.symm)
  -- split off the zeros outside `R/2`
  set Sout := S.filter fun u => ¬ ‖u - c‖ < R / 2
  refine ⟨fun z => (∏ u ∈ Sout, (z - u) ^ (D u).toNat) * g z, ?_, ?_, ?_⟩
  · intro z hz
    refine AnalyticAt.mul ?_ (hg z hz)
    exact Finset.analyticAt_fun_prod _ fun u _ => ((analyticAt_id.sub analyticAt_const).pow _)
  · intro z hz
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ ?_)
      (hg0 ⟨z, ball_subset_closedBall (ball_subset_ball (by linarith) hz)⟩)
    intro h
    rw [sub_eq_zero] at h
    rw [Finset.mem_filter] at hu
    rw [mem_ball, dist_eq_norm, h] at hz
    exact hu.2 hz
  · intro z hz
    rw [heq z hz, zerosIn, ← mul_assoc, Finset.prod_filter_mul_prod_filter_not]

/-- The zero-polynomial `Π_{u ∈ Z} (z − u)^{m_u}`. -/
noncomputable def Pin (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  ∏ u ∈ zerosIn f c R (R / 2), (z - u) ^ (divB f c R u).toNat

theorem mem_zerosIn {f : ℂ → ℂ} {c u : ℂ} {R r : ℝ} (hu : u ∈ zerosIn f c R r) :
    ‖u - c‖ < r ∧ divB f c R u ≠ 0 := by
  rw [zerosIn, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support] at hu
  exact ⟨hu.2, hu.1⟩

theorem ne_of_mem_zerosIn (hf : Differentiable ℂ f) (hfc : f c ≠ 0) {u : ℂ} {r : ℝ}
    (hu : u ∈ zerosIn f c R r) : u ≠ c := by
  rintro rfl
  apply (mem_zerosIn hu).2
  by_cases hcR : u ∈ closedBall u R
  · rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (closedBall u R)) hcR,
      (hf.analyticAt u).analyticOrderAt_eq_zero.2 hfc]
    simp
  · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hcR

theorem logDeriv_Pin {z : ℂ} (hz : ∀ u ∈ zerosIn f c R (R / 2), z ≠ u) :
    logDeriv (Pin f c R) z = ∑ u ∈ zerosIn f c R (R / 2), ((divB f c R u).toNat : ℂ) / (z - u) := by
  have e : Pin f c R = fun w => ∏ u ∈ zerosIn f c R (R / 2), (w - u) ^ (divB f c R u).toNat := by
    ext w; simp [Pin, Finset.prod_apply]
  rw [e, logDeriv_prod (f := fun (u : ℂ) (w : ℂ) => (w - u) ^ (divB f c R u).toNat) (x := z)
    (fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hz u hu)))
    (fun u _ => (differentiableAt_id.sub_const u).pow _)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hd : DifferentiableAt ℂ (fun w : ℂ => w - u) z := differentiableAt_id.sub_const u
  rw [logDeriv_fun_pow hd ((divB f c R u).toNat)]
  have hlin : logDeriv (fun w : ℂ => w - u) z = 1 / (z - u) := by
    rw [logDeriv_apply]
    simp
  rw [hlin]
  ring

set_option maxHeartbeats 1000000 in
/-- **Landau's lemma.** `f` entire, `f(c) ≠ 0`, `(abs (f)) ≤ B` on `(abs (z − c)) ≤ R`, `(abs (f(c))) < B`. For
`(abs (z − c)) ≤ R/4` with `f(z) ≠ 0`:
`(abs (f'(z)/f(z) − Σ_{))ρ−c(abs (<R/2} m_ρ/(z − ρ))) ≤ 48 log(B/(abs (f(c))))/R`. -/
theorem landau (hf : Differentiable ℂ f) (hfc : f c ≠ 0) (hR : 0 < R) {B : ℝ}
    (hB : ∀ z ∈ closedBall c R, ‖f z‖ ≤ B) (hBc : ‖f c‖ < B) {z : ℂ} (hz : z ∈ closedBall c (R / 4))
    (hfz : f z ≠ 0) :
    ‖logDeriv f z - ∑ u ∈ zerosIn f c R (R / 2), ((divB f c R u).toNat : ℂ) / (z - u)‖ ≤
      48 * Real.log (B / ‖f c‖) / R := by
  obtain ⟨g, hg, hg0, hfg⟩ := factor_ball hf hfc hR
  set Z := zerosIn f c R (R / 2) with hZ
  set A := Real.log (B / ‖f c‖) with hA
  have hfc0 : 0 < ‖f c‖ := norm_pos_iff.2 hfc
  have hA0 : 0 < A := Real.log_pos (by rw [one_lt_div hfc0]; exact hBc)
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hfg' : ∀ w ∈ closedBall c R, f w = Pin f c R w * g w := hfg
  -- `P(c) ≠ 0`, `g(c) ≠ 0`
  have hPc : Pin f c R c ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (ne_of_mem_zerosIn hf hfc hu).symm)
  have hgc : g c ≠ 0 := hg0 c (mem_ball_self (by linarith))
  -- maximum principle: `(abs (g)) ≤ (B/(abs (f c)))(abs (g c))` on the closed ball
  have hgd : DifferentiableOn ℂ g (closedBall c R) := hg.differentiableOn
  have hmax : ∀ w ∈ closedBall c R, ‖g w‖ ≤ B / ‖Pin f c R c‖ := by
    intro w hw
    have hdc : DiffContOnCl ℂ g (ball c R) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball c hR.ne']; exact hgd
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (fun v hv => ?_)
      (by rw [closure_ball c hR.ne']; exact hw)
    rw [frontier_ball c hR.ne', mem_sphere, dist_eq_norm] at hv
    have hvR : v ∈ closedBall c R := by rw [mem_closedBall, dist_eq_norm, hv]
    have hPv : ‖Pin f c R c‖ ≤ ‖Pin f c R v‖ := by
      simp only [Pin, norm_prod, norm_pow]
      refine Finset.prod_le_prod (fun u _ => by positivity) fun u hu => ?_
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have h1 := (mem_zerosIn hu).1
      have h2 : ‖v - c‖ ≤ ‖v - u‖ + ‖u - c‖ := by
        calc ‖v - c‖ = ‖(v - u) + (u - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev c u]; linarith
    have hPv0 : 0 < ‖Pin f c R c‖ := norm_pos_iff.2 hPc
    have := hB v hvR
    rw [hfg' v hvR, norm_mul] at this
    rw [le_div_iff₀ hPv0]
    calc ‖g v‖ * ‖Pin f c R c‖ ≤ ‖g v‖ * ‖Pin f c R v‖ := mul_le_mul_of_nonneg_left hPv (norm_nonneg _)
      _ = ‖Pin f c R v‖ * ‖g v‖ := by ring
      _ ≤ B := this
  have hgc' : ‖g c‖ = ‖f c‖ / ‖Pin f c R c‖ := by
    rw [hfg' c hcR, norm_mul]; field_simp
  -- a logarithm of `g/g(c)` on `ball c (R/2)`
  set r := R / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hball : ball c r ⊆ closedBall c R := fun w hw =>
    ball_subset_closedBall (ball_subset_ball (by rw [hr]; linarith) hw)
  have hqd : DifferentiableOn ℂ (fun w => deriv g w / g w) (ball c r) := by
    intro w hw
    have hga : AnalyticAt ℂ g w := hg w (hball hw)
    exact (hga.deriv.differentiableAt.div hga.differentiableAt (hg0 w hw)).differentiableWithinAt
  obtain ⟨H, hHc, hH⟩ := hqd.isExactOn_ball.with_val_at c 0
  have hexp : ∀ w ∈ ball c r, g w = g c * Complex.exp (H w) := by
    have hE : ∀ w ∈ ball c r, HasDerivAt (fun w => g w * Complex.exp (-H w)) 0 w := by
      intro w hw
      have hga : HasDerivAt g (deriv g w) w := (hg w (hball hw)).differentiableAt.hasDerivAt
      have := hga.mul (hH w hw).neg.cexp
      refine this.congr_deriv ?_
      have hgw := hg0 w hw
      field_simp
      ring
    intro w hw
    have h := isOpen_ball.is_const_of_deriv_eq_zero (isPreconnected_ball : IsPreconnected (ball c r))
      (f := fun w => g w * Complex.exp (-H w))
      (fun w hw => (hE w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hE w hw).deriv) hw (mem_ball_self hr0)
    simp only [hHc, neg_zero, Complex.exp_zero, mul_one] at h
    calc g w = g w * Complex.exp (-H w) * Complex.exp (H w) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = g c * Complex.exp (H w) := by rw [h]
  have hReH : ∀ w ∈ ball c r, (H w).re ≤ A := by
    intro w hw
    have h1 : ‖g w‖ = ‖g c‖ * Real.exp (H w).re := by
      rw [hexp w hw, norm_mul, Complex.norm_exp]
    have h2 := hmax w (hball hw)
    have hgc0 : 0 < ‖g c‖ := norm_pos_iff.2 hgc
    rw [hA, Real.le_log_iff_exp_le (div_pos (by linarith) hfc0)]
    rw [h1, hgc'] at h2
    have hPc0 : 0 < ‖Pin f c R c‖ := norm_pos_iff.2 hPc
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hPc0] at h2
    rw [le_div_iff₀ hfc0]; linarith
  -- Borel–Carathéodory on `ball c r`
  have hBC : ∀ w ∈ closedBall c (3 * R / 8), ‖H w‖ ≤ 6 * A := by
    intro w hw
    have hFd : DifferentiableOn ℂ (fun v => H (c + v)) (ball 0 r) := by
      intro v hv
      have hv' : c + v ∈ ball c r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball, dist_zero_right] at hv
      exact ((hH _ hv').differentiableAt.comp v
        (differentiableAt_const _ |>.add differentiableAt_id)).differentiableWithinAt
    have hFre : Set.MapsTo (fun v => H (c + v)) (ball 0 r) {z | z.re ≤ A} := by
      intro v hv
      have hv' : c + v ∈ ball c r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball, dist_zero_right] at hv
      exact hReH _ hv'
    have hwv : w - c ∈ ball (0:ℂ) r := by
      rw [mem_ball, dist_zero_right]
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [hr]; linarith
    have h := Complex.borelCaratheodory_zero hA0 hFd hFre hr0 hwv (by simp [hHc])
    simp only [add_sub_cancel] at h
    have hn : ‖w - c‖ ≤ 3 * R / 8 := by rwa [mem_closedBall, dist_eq_norm] at hw
    refine h.trans ?_
    rw [div_le_iff₀ (by rw [hr]; linarith)]
    rw [hr]; nlinarith [norm_nonneg (w - c)]
  -- Cauchy estimate at `z`
  have hzc : ‖z - c‖ ≤ R / 4 := by rwa [mem_closedBall, dist_eq_norm] at hz
  have hzr : z ∈ ball c r := by rw [mem_ball, dist_eq_norm, hr]; linarith
  have hderiv : ‖deriv H z‖ ≤ 6 * A / (R / 8) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ (fun w hw => ?_)
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball z (by linarith : R / 8 ≠ 0)]
      intro w hw
      refine (hH w ?_).differentiableAt.differentiableWithinAt
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball, dist_eq_norm, hr]
      have : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
        calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    · refine hBC w ?_
      rw [mem_sphere, dist_eq_norm] at hw
      rw [mem_closedBall, dist_eq_norm]
      have : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
        calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
  -- identify `H'(z) = f'/f(z) − P'/P(z)`
  have hzZ : ∀ u ∈ Z, z ≠ u := by
    intro u hu h
    rw [h] at hfz
    apply hfz
    have hu' := (mem_zerosIn hu).2
    have hucR : u ∈ closedBall c R := by
      rw [mem_closedBall, dist_eq_norm]; linarith [(mem_zerosIn hu).1]
    rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (closedBall c R)) hucR] at hu'
    by_contra hne
    exact hu' (by rw [(hf.analyticAt u).analyticOrderAt_eq_zero.2 hne]; simp)
  have hPz : Pin f c R z ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hzZ u hu))
  have hgz : g z ≠ 0 := hg0 z hzr
  have hloc : f =ᶠ[𝓝 z] fun w => Pin f c R w * g w := by
    have : ball c R ∈ 𝓝 z := isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; linarith)
    filter_upwards [this] with w hw
    exact hfg' w (ball_subset_closedBall hw)
  have hPd : DifferentiableAt ℂ (Pin f c R) z := by
    have : Pin f c R = fun w => ∏ u ∈ Z, (w - u) ^ (divB f c R u).toNat := rfl
    rw [this]
    exact DifferentiableAt.fun_finsetProd fun u _ => (differentiableAt_id.sub_const u).pow _
  have hgd' : DifferentiableAt ℂ g z := (hg z (hball hzr)).differentiableAt
  have hlog : logDeriv f z = logDeriv (Pin f c R) z + deriv H z := by
    rw [(logDeriv_congr_nhds hloc).eq_of_nhds]
    have := logDeriv_mul (f := Pin f c R) (g := g) z hPz hgz hPd hgd'
    rw [this, (hH z hzr).deriv,
      logDeriv_apply g]
  rw [hlog, logDeriv_Pin hzZ, add_sub_cancel_left]
  refine hderiv.trans (le_of_eq ?_)
  field_simp
  ring



theorem divB_eq_of_mem {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c c' u : ℂ} {R R' : ℝ}
    (hu : u ∈ Metric.closedBall c R) (hu' : u ∈ Metric.closedBall c' R') :
    divB f c R u = divB f c' R' u := by
  rw [divB, divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c R)) hu,
    MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c' R')) hu']

/-- `Σ_{u ∈ zerosIn f c R r} m_u ≤ Σᶠ divisor(closedBall c (abs (r)))` (for `r ≤ R`). -/
theorem sum_zerosIn_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} {R r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) :
    ((∑ u ∈ zerosIn f c R r, (divB f c R u).toNat : ℕ) : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall c (abs (r))) u : ℤ) : ℝ) := by
  set D := MeromorphicOn.divisor f (Metric.closedBall c (abs (r)))
  have hfa : AnalyticOnNhd ℂ f (Metric.closedBall c (abs (r))) := fun z _ => hf.analyticAt z
  have hDnn : ∀ u, 0 ≤ D u := fun u => (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa) u
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c (abs (r)))
  have hS : zerosIn f c R r ⊆ hfin.toFinset := by
    intro u hu
    obtain ⟨hur, hu0⟩ := mem_zerosIn hu
    have hu1 : u ∈ Metric.closedBall c R := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    have hu2 : u ∈ Metric.closedBall c (abs (r)) := by
      rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hr]; linarith
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    rw [divB_eq_of_mem hf hu1 hu2] at hu0
    exact hu0
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)]
  push_cast
  have e : ∀ u ∈ zerosIn f c R r, ((divB f c R u).toNat : ℝ) = (D u : ℝ) := by
    intro u hu
    obtain ⟨hur, -⟩ := mem_zerosIn hu
    have hu1 : u ∈ Metric.closedBall c R := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    have hu2 : u ∈ Metric.closedBall c (abs (r)) := by
      rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hr]; linarith
    rw [divB_eq_of_mem hf hu1 hu2]
    have := hDnn u
    exact_mod_cast Int.toNat_of_nonneg this
  rw [Finset.sum_congr rfl e]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS fun u _ _ => by exact_mod_cast hDnn u

theorem card_zerosIn_le {f : ℂ → ℂ} {c : ℂ} {R r : ℝ} (hf : Differentiable ℂ f) :
    ((zerosIn f c R r).card : ℝ) ≤ ((∑ u ∈ zerosIn f c R r, (divB f c R u).toNat : ℕ) : ℝ) := by
  have hfa : AnalyticOnNhd ℂ f (Metric.closedBall c R) := fun z _ => hf.analyticAt z
  have hDnn := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa
  rw [Finset.card_eq_sum_ones]
  push_cast
  refine Finset.sum_le_sum fun u hu => ?_
  have h0 := (mem_zerosIn hu).2
  have hnn : 0 ≤ divB f c R u := hDnn u
  have : 1 ≤ (divB f c R u).toNat := by omega
  exact_mod_cast this

theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : (0:ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx']
  simp

theorem Gamma_le_one_of_mem {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 1) (y := 2) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [Real.Gamma_one, Real.Gamma_two, max_self] at h
  exact h

theorem Gamma_le_24 {x : ℝ} (h1 : 3 / 8 ≤ x) (h2 : x ≤ 5) : Real.Gamma x ≤ 24 := by
  have h38 : Real.Gamma (3 / 8) ≤ 8 / 3 := by
    have e := Real.Gamma_add_one (s := 3 / 8) (by norm_num)
    have h := Gamma_le_one_of_mem (x := 3 / 8 + 1) (by norm_num) (by norm_num)
    rw [e] at h
    nlinarith
  have h5 : Real.Gamma 5 = 24 := by
    rw [show (5:ℝ) = ((4:ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 3 / 8) (y := 5) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [h5] at h
  exact h.trans (max_le (by linarith) le_rfl)

theorem norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp (abs (w.im)) := by
  have h : ‖Complex.sin w‖ ≤ (Real.exp w.im + Real.exp (-w.im)) / 2 := by
    rw [Complex.sin, norm_div, norm_mul]
    simp only [Complex.norm_I, mul_one, Complex.norm_ofNat]
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_exp, Complex.norm_exp]
    simp [Complex.mul_re]
  refine h.trans ?_
  rcases le_total 0 w.im with hw | hw
  · rw [abs_of_nonneg hw]
    have := Real.exp_le_exp.2 (show -w.im ≤ w.im by linarith); linarith
  · rw [abs_of_nonpos hw]
    have := Real.exp_le_exp.2 (show w.im ≤ -w.im by linarith); linarith

/-- `(abs (Γ(w))) ≥ π e^{−π(abs (ℑw))}/24` for `−4 ≤ ℜw ≤ 5/8`, `ℑw ≠ 0`. -/

theorem Gamma_le_40320 {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 9) : Real.Gamma x ≤ 40320 := by
  have h34 : Real.Gamma (3 / 4) ≤ 24 := Gamma_le_24 (by norm_num) (by norm_num)
  have h9 : Real.Gamma 9 = 40320 := by
    rw [show (9:ℝ) = ((8:ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 3 / 4) (y := 9) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [h9] at h
  exact h.trans (max_le (by linarith) le_rfl)

/-- `(abs (sin z)) ≤ 1.18 (abs (z)) e^{(abs (ℑz))}`. -/
theorem norm_sin_le_mul (z : ℂ) : ‖Complex.sin z‖ ≤ 1.18 * ‖z‖ * Real.exp (abs (z.im)) := by
  have he : 1 ≤ Real.exp (abs (z.im)) := Real.one_le_exp (abs_nonneg _)
  by_cases h : ‖z‖ ≤ 1
  · have hb := Complex.sin_bound h
    have h1 : ‖Complex.sin z‖ ≤ ‖z - z ^ 3 / 6‖ + ‖z‖ ^ 5 / 100 := by
      have := norm_sub_norm_le (Complex.sin z) (z - z ^ 3 / 6); linarith
    have h2 : ‖z - z ^ 3 / 6‖ ≤ ‖z‖ + ‖z‖ ^ 3 / 6 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_pow]; norm_num
    have hz0 := norm_nonneg z
    have h3 : ‖z‖ ^ 3 ≤ ‖z‖ := by nlinarith [pow_le_one₀ hz0 h (n := 2)]
    have h5 : ‖z‖ ^ 5 ≤ ‖z‖ := by nlinarith [pow_le_one₀ hz0 h (n := 4)]
    nlinarith
  · push Not at h
    refine (norm_sin_le_exp z).trans ?_
    nlinarith [Real.exp_pos (abs (z.im))]

/-- The functional equation for `zetaF`: for `w ≠ 0`, `ℜw ≤ 1/4`,
`zetaF(w) = (w − 1) · 2 (2π)^{w−1} Γ(1−w) sin(πw/2) · zetaF(1 − w)/(−w)`. -/
theorem zetaF_left_eq {w : ℂ} (hw0 : w ≠ 0) (hre : w.re ≤ 1 / 4) :
    zetaF w = (w - 1) * (2 * (2 * π) ^ (-(1 - w)) * Complex.Gamma (1 - w) *
      Complex.sin (π * w / 2) * (zetaF (1 - w) / (-w))) := by
  have hw1 : w ≠ 1 := by intro h; rw [h] at hre; simp at hre; linarith
  have h1w : 1 - w ≠ 1 := by intro h; apply hw0; linear_combination -h
  have hFE := riemannZeta_one_sub (s := 1 - w) (fun n h => by
    have := congrArg Complex.re h; simp at this; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) h1w
  rw [show 1 - (1 - w) = w by ring] at hFE
  rw [zetaF_of_ne_fact hw1, hFE, zetaF_of_ne_fact h1w]
  have hcos : Complex.cos (π * (1 - w) / 2) = Complex.sin (π * w / 2) := by
    rw [show (π : ℂ) * (1 - w) / 2 = π / 2 - π * w / 2 by ring, Complex.cos_pi_div_two_sub]
  rw [hcos]
  field_simp
  ring

/-- **Growth on the left**: for `−8 ≤ ℜw ≤ 1/4`,
`(abs (zetaF(w))) ≤ 1.18·π·40320 · (abs (w − 1)) e^{π(abs (ℑw))/2} ((abs (1 − w)) + (abs (1 − w))(abs (w))/(1 − ℜw))`. -/
theorem norm_zetaF_left {w : ℂ} (h1 : -8 ≤ w.re) (h2 : w.re ≤ 1 / 4) :
    ‖zetaF w‖ ≤ 1.18 * π * 40320 * ‖w - 1‖ * Real.exp (π * (abs (w.im)) / 2) *
      (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by
  have hpi := Real.pi_gt_three
  have hR0 : 0 < 1 - w.re := by linarith
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : zetaF 0 = 1 / 2 := by
      rw [zetaF_of_ne_fact (by norm_num), riemannZeta_zero]; norm_num
    rw [h0]
    simp only [zero_sub, norm_neg, norm_one, Complex.zero_im, abs_zero, mul_zero, zero_div,
      Real.exp_zero, mul_one, sub_zero, norm_zero, Complex.zero_re, div_one, add_zero]
    norm_num
    nlinarith
  rw [zetaF_left_eq hw0 h2]
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hcp : ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ ≤ 1 := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    simp; linarith
  have hG : ‖Complex.Gamma (1 - w)‖ ≤ 40320 := by
    have hre1 : (1 - w).re = 1 - w.re := by simp
    refine (norm_Gamma_le_Gamma_re (by rw [hre1]; linarith)).trans ?_
    rw [hre1]; exact Gamma_le_40320 (by linarith) (by linarith)
  have hsin : ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * (abs (w.im)) / 2) := by
    refine (norm_sin_le_mul _).trans (le_of_eq ?_)
    have hn : ‖(π : ℂ) * w / 2‖ = π / 2 * ‖w‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num; ring
    have him : ((π : ℂ) * w / 2).im = π * w.im / 2 := by simp
    rw [hn, him, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  have hZ : ‖zetaF (1 - w)‖ ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by
    have hre1 : (1 - w).re = 1 - w.re := by simp
    have := growth_right_fact (s := 1 - w) (by rw [hre1]; linarith)
    rwa [hre1, show (1 - w - 1) = -w by ring, norm_neg] at this
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
  have hZ0 : 0 ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by positivity
  have hE := Real.exp_pos (π * (abs (w.im)) / 2)
  calc ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
        ‖Complex.sin (π * w / 2)‖ * (‖zetaF (1 - w)‖ / ‖w‖))
      = ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
          (‖Complex.sin (π * w / 2)‖ / ‖w‖) * ‖zetaF (1 - w)‖) := by ring
    _ ≤ ‖w - 1‖ * (2 * 1 * 40320 * (1.18 * (π / 2) * Real.exp (π * (abs (w.im)) / 2)) *
          (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))) := by
        gcongr
        rw [div_le_iff₀ hwn]
        calc ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * (abs (w.im)) / 2) := hsin
          _ = _ := by ring
    _ = _ := by ring


def LDZ (f : ℂ → ℂ) (B : ℝ → ℝ) (D : ℝ) : Prop :=
  Differentiable ℂ f ∧
  (∀ T : ℝ, 0.355 ≤ ‖f (2 + T * I)‖) ∧
  (∀ T : ℝ, ‖f (2 + T * I)‖ < B T) ∧
  (∀ T : ℝ, ∀ w ∈ Metric.closedBall (2 + T * I) 10, ‖f w‖ ≤ B T) ∧
  (∀ T : ℝ, 1 ≤ B T) ∧
  (∀ T T' : ℝ, (abs (T)) ≤ (abs (T')) → B T ≤ B T') ∧
  (∀ T : ℝ, Real.log (B T / 0.355) ≤ D + 37 + 2.6 * (abs (T))) ∧
  0 ≤ D ∧
  (∀ s : ℂ, -1 < s.re → s.re < 0 → f s ≠ 0) ∧
  (∀ s : ℂ, 1 < s.re → f s ≠ 0)

lemma ldz_diff {f : ℂ → ℂ} {B : ℝ → ℝ} {D : ℝ} (hd : LDZ f B D) : Differentiable ℂ f := hd.1
lemma ldz_center_ge {f : ℂ → ℂ} {B : ℝ → ℝ} {D : ℝ} (hd : LDZ f B D) :
    ∀ T : ℝ, 0.355 ≤ ‖f (2 + T * I)‖ := hd.2.1
lemma ldz_center_lt {f : ℂ → ℂ} {B : ℝ → ℝ} {D : ℝ} (hd : LDZ f B D) :
    ∀ T : ℝ, ‖f (2 + T * I)‖ < B T := hd.2.2.1
lemma ldz_bound {f : ℂ → ℂ} {B : ℝ → ℝ} {D : ℝ} (hd : LDZ f B D) :
    ∀ T : ℝ, ∀ w ∈ Metric.closedBall (2 + T * I) 10, ‖f w‖ ≤ B T := hd.2.2.2.1
lemma ldz_B_ge {f : ℂ → ℂ} {B : ℝ → ℝ} {D : ℝ} (hd : LDZ f B D) : ∀ T : ℝ, 1 ≤ B T :=
  hd.2.2.2.2.1
lemma ldz_B_mono {f : ℂ → ℂ} {B : ℝ → ℝ} {D : ℝ} (hd : LDZ f B D) :
    ∀ T T' : ℝ, (abs (T)) ≤ (abs (T')) → B T ≤ B T' := hd.2.2.2.2.2.1
lemma ldz_logB_lin {f : ℂ → ℂ} {B : ℝ → ℝ} {D : ℝ} (hd : LDZ f B D) :
    ∀ T : ℝ, Real.log (B T / 0.355) ≤ D + 37 + 2.6 * (abs (T)) := hd.2.2.2.2.2.2.1
lemma ldz_D_nonneg {f : ℂ → ℂ} {B : ℝ → ℝ} {D : ℝ} (hd : LDZ f B D) : 0 ≤ D :=
  hd.2.2.2.2.2.2.2.1
lemma ldz_nz_strip {f : ℂ → ℂ} {B : ℝ → ℝ} {D : ℝ} (hd : LDZ f B D) :
    ∀ s : ℂ, -1 < s.re → s.re < 0 → f s ≠ 0 := hd.2.2.2.2.2.2.2.2.1
lemma ldz_nz_right {f : ℂ → ℂ} {B : ℝ → ℝ} {D : ℝ} (hd : LDZ f B D) :
    ∀ s : ℂ, 1 < s.re → f s ≠ 0 := hd.2.2.2.2.2.2.2.2.2

theorem logDeriv_nearD {f : ℂ → ℂ} {B : ℝ → ℝ} {D : ℝ} (hd : LDZ f B D) {T : ℝ} {z : ℂ} (hz : z ∈ closedBall (2 + T * I) (10 / 4))
    (hLz : f z ≠ 0) :
    ‖logDeriv f z - ∑ u ∈ zerosIn f (2 + T * I) 10 (10 / 2),
        ((divB f (2 + T * I) 10 u).toNat : ℂ) / (z - u)‖ ≤
      4.8 * Real.log (B T / 0.355) := by
  have hc := (ldz_center_ge hd) T
  have hc0 : f (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hB := (ldz_B_ge hd) T
  have hcB : ‖f (2 + T * I)‖ < B T := (ldz_center_lt hd) T
  have h := landau ((ldz_diff hd)) hc0 (by norm_num : (0:ℝ) < 10)
    (fun w hw => (ldz_bound hd) _ _ hw) hcB hz hLz
  refine h.trans ?_
  have hpos : 0 < B T / ‖f (2 + T * I)‖ := div_pos (by linarith) (by linarith)
  have hle : Real.log (B T / ‖f (2 + T * I)‖) ≤ Real.log (B T / 0.355) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_left (by linarith) (by norm_num) hc)
  calc 48 * Real.log (B T / ‖f (2 + T * I)‖) / 10
      = 4.8 * Real.log (B T / ‖f (2 + T * I)‖) := by ring
    _ ≤ 4.8 * Real.log (B T / 0.355) := by gcongr

theorem zero_count_5D {f : ℂ → ℂ} {B : ℝ → ℝ} {D : ℝ} (hd : LDZ f B D) (T : ℝ) :
    ((∑ᶠ u, MeromorphicOn.divisor f (closedBall (2 + T * I) (abs ((5 : ℝ)))) u : ℤ) : ℝ) ≤
      Real.log (B T / 0.355) / Real.log 2 := by
  have hc := (ldz_center_ge hd) T
  have hc0 : f (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hB := (ldz_B_ge hd) T
  have hf : AnalyticOnNhd ℂ f (closedBall (2 + T * I) (abs ((10 : ℝ)))) := fun z _ =>
    ((ldz_diff hd)).analyticAt z
  have h := hf.sum_divisor_le (r := 5) (R := 10) (by norm_num) (by norm_num) (by linarith) hc0
    (fun w hw => (ldz_bound hd) _ _ (sphere_subset_closedBall (by
      rwa [abs_of_pos (by norm_num : (0:ℝ) < 10)] at hw)))
  refine h.trans ?_
  have hpos : 0 < B T / ‖f (2 + T * I)‖ := div_pos (by linarith) (by linarith)
  have hle : Real.log (B T / ‖f (2 + T * I)‖) ≤ Real.log (B T / 0.355) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_left (by linarith) (by norm_num) hc)
  rw [show (10:ℝ) / 5 = 2 by norm_num]
  exact div_le_div_of_nonneg_right hle (Real.log_nonneg (by norm_num))

theorem norm_logDeriv_leD {f : ℂ → ℂ} {B : ℝ → ℝ} {D : ℝ} (hd : LDZ f B D) {T : ℝ} {z : ℂ} (hz : z ∈ Metric.closedBall (2 + T * I) (10 / 4)) {δ : ℝ}
    (hδ : 0 < δ) (hfar : ∀ u ∈ zerosIn f (2 + T * I) 10 (10 / 2), δ ≤ ‖z - u‖)
    (hLz : f z ≠ 0) :
    ‖logDeriv f z‖ ≤
      Real.log (B T / 0.355) / Real.log 2 / δ + 4.8 * Real.log (B T / 0.355) := by
  have hf := (ldz_diff hd)
  have h1 := logDeriv_nearD hd hz hLz
  set Z := zerosIn f (2 + T * I) 10 (10 / 2)
  have hsum : ‖∑ u ∈ Z, ((divB f (2 + T * I) 10 u).toNat : ℂ) / (z - u)‖ ≤
      (∑ u ∈ Z, (divB f (2 + T * I) 10 u).toNat : ℕ) / δ := by
    refine (norm_sum_le _ _).trans ?_
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (by positivity) hδ (hfar u hu)
  have hcnt := sum_zerosIn_le hf (c := 2 + T * I) (R := 10) (r := 10 / 2) (by norm_num) (by norm_num)
  have h5 := zero_count_5D hd T
  rw [show (10 : ℝ) / 2 = 5 by norm_num] at hcnt
  have hcnt' : ((∑ u ∈ Z, (divB f (2 + T * I) 10 u).toNat : ℕ) : ℝ) ≤
      Real.log (B T / 0.355) / Real.log 2 := by
    have : Z = zerosIn f (2 + T * I) 10 5 := by
      simp only [Z]; norm_num
    rw [this]; exact hcnt.trans h5
  calc ‖logDeriv f z‖
      ≤ ‖∑ u ∈ Z, ((divB f (2 + T * I) 10 u).toNat : ℂ) / (z - u)‖ +
          ‖logDeriv f z - ∑ u ∈ Z, ((divB f (2 + T * I) 10 u).toNat : ℂ) / (z - u)‖ := by
        have := norm_add_le (∑ u ∈ Z, ((divB f (2 + T * I) 10 u).toNat : ℂ) / (z - u))
          (logDeriv f z - ∑ u ∈ Z, ((divB f (2 + T * I) 10 u).toNat : ℂ) / (z - u))
        rwa [add_sub_cancel] at this
    _ ≤ Real.log (B T / 0.355) / Real.log 2 / δ + 4.8 * Real.log (B T / 0.355) := by
        refine add_le_add (hsum.trans ?_) h1
        exact div_le_div_of_nonneg_right hcnt' hδ.le

theorem mem_zerosIn_of_zeroD {f : ℂ → ℂ} {B : ℝ → ℝ} {D : ℝ} (hd : LDZ f B D) {c u : ℂ}
    {R r : ℝ} (hrR : r ≤ R) (hu : ‖u - c‖ < r) (hLu : f u = 0) :
    u ∈ zerosIn f c R r := by
  have hf := (ldz_diff hd)
  have huR : u ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith
  rw [zerosIn, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support]
  refine ⟨?_, hu⟩
  rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
    (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c R)) huR]
  intro h
  have hord : analyticOrderAt f u ≠ 0 := by
    rw [Ne, (hf.analyticAt u).analyticOrderAt_eq_zero]; exact not_not.2 hLu
  have hfin : analyticOrderAt f u ≠ ⊤ := by
    have h2 : f 2 ≠ 0 :=
      (ldz_nz_right hd) _ (by norm_num)
    have hc0 : analyticOrderAt f 2 ≠ ⊤ := by
      rw [(hf.analyticAt 2).analyticOrderAt_eq_zero.2 h2]; simp
    exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f Set.univ)
      isPreconnected_univ (Set.mem_univ 2) (Set.mem_univ u) hc0
  apply hord
  revert h
  cases hk : analyticOrderAt f u with
  | top => exact absurd hk hfin
  | coe n => simp

theorem norm_logDeriv_leftD {f : ℂ → ℂ} {B : ℝ → ℝ} {D : ℝ} (hd : LDZ f B D) (y : ℝ) :
    ‖logDeriv f (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
      Real.log (B y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (B y / 0.355) := by
  set z : ℂ := ((-1 / 2 : ℝ) : ℂ) + y * I with hz
  have hzc : z ∈ Metric.closedBall (2 + y * I) (10 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm, hz]
    have : ((-1 / 2 : ℝ) : ℂ) + y * I - (2 + y * I) = ((-5 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hLz : f z ≠ 0 := (ldz_nz_strip hd) _ (by simp [hz]; norm_num)
    (by simp [hz]; norm_num)
  refine norm_logDeriv_leD hd hzc (by norm_num) (fun u hu => ?_) hLz
  have hLu : f u = 0 := by
    have hf := (ldz_diff hd)
    obtain ⟨hur, hu0⟩ := mem_zerosIn hu
    have huR : u ∈ Metric.closedBall (2 + y * I) 10 := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall _ 10)) huR] at hu0
    by_contra hne
    exact hu0 (by rw [(hf.analyticAt u).analyticOrderAt_eq_zero.2 hne]; simp)
  have hre : u.re ≤ -1 ∨ 0 ≤ u.re := by
    by_contra hcon
    push Not at hcon
    exact (ldz_nz_strip hd) _ hcon.1 hcon.2 hLu
  have := Complex.abs_re_le_norm (z - u)
  have hzre : z.re = -1 / 2 := by simp [hz]
  rw [Complex.sub_re, hzre] at this
  rcases hre with h | h
  · rw [abs_of_nonneg (by linarith)] at this; linarith
  · rw [abs_of_nonpos (by linarith)] at this; linarith

theorem Bz_ge (T : ℝ) : 4e5 * ((abs (T)) + 22) ^ 3 ≤ Bz T := by
  unfold Bz
  have : 1 ≤ Real.exp (π * ((abs (T)) + 10) / 2) := Real.one_le_exp (by positivity)
  have h0 : 0 ≤ 4e5 * ((abs (T)) + 22) ^ 3 := by positivity
  nlinarith

theorem one_le_Bz (T : ℝ) : 1 ≤ Bz T := by
  have := Bz_ge T
  have h : (1:ℝ) ≤ 4e5 * ((abs (T)) + 22) ^ 3 := by
    have : (22:ℝ) ^ 3 ≤ ((abs (T)) + 22) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [abs_nonneg T]) 3
    nlinarith
  linarith

theorem Bz_mono {T T' : ℝ} (h : (abs (T)) ≤ (abs (T'))) : Bz T ≤ Bz T' := by
  unfold Bz
  have h1 : ((abs (T)) + 22) ^ 3 ≤ ((abs (T')) + 22) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h2 : Real.exp (π * ((abs (T)) + 10) / 2) ≤ Real.exp (π * ((abs (T')) + 10) / 2) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)

theorem norm_zetaF_le_Bz (T : ℝ) {w : ℂ} (hw : w ∈ closedBall (2 + T * I) 10) :
    ‖zetaF w‖ ≤ Bz T := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm (w - (2 + T * I))
  have him := Complex.abs_im_le_norm (w - (2 + T * I))
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im,
    Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, add_zero] at hre him
  have hwim1 : (abs (w.im)) ≤ (abs (T)) + 10 := by
    have := abs_sub_abs_le_abs_sub w.im T; linarith [abs_sub_comm w.im T]
  have hre1 : -8 ≤ w.re := by linarith [neg_abs_le (w.re - 2)]
  have hre2 : w.re ≤ 12 := by linarith [le_abs_self (w.re - 2)]
  have hT0 := abs_nonneg T
  have hwn : ‖w‖ ≤ (abs (T)) + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    have : (abs (w.re)) ≤ 12 := abs_le.2 ⟨by linarith, hre2⟩
    linarith
  have hw1 : ‖w - 1‖ ≤ (abs (T)) + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have : (abs ((w - 1).re)) ≤ 11 := by simp; rw [abs_le]; constructor <;> linarith
    have h2 : (abs ((w - 1).im)) = (abs (w.im)) := by simp
    linarith
  have h1w : ‖1 - w‖ ≤ (abs (T)) + 22 := by rw [norm_sub_rev]; exact hw1
  have hB := Bz_ge T
  rcases le_total w.re (1 / 4) with h | h
  · refine (norm_zetaF_left hre1 h).trans ?_
    have hR : 3 / 4 ≤ 1 - w.re := by linarith
    have hX : ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ 1.38 * ((abs (T)) + 22) ^ 2 := by
      have h3 : ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ ((abs (T)) + 22) * ((abs (T)) + 22) / (3 / 4) := by
        apply div_le_div₀ (by positivity) (mul_le_mul h1w hwn (norm_nonneg _) (by positivity))
          (by norm_num) hR
      nlinarith
    have hE : Real.exp (π * (abs (w.im)) / 2) ≤ Real.exp (π * ((abs (T)) + 10) / 2) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    have hpi := Real.pi_lt_d4
    calc 1.18 * π * 40320 * ‖w - 1‖ * Real.exp (π * (abs (w.im)) / 2) *
          (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))
        ≤ 1.18 * 3.1416 * 40320 * ((abs (T)) + 22) * Real.exp (π * ((abs (T)) + 10) / 2) *
          (1.38 * ((abs (T)) + 22) ^ 2) := by gcongr
      _ ≤ Bz T := by
          unfold Bz
          have hE0 := Real.exp_pos (π * ((abs (T)) + 10) / 2)
          have : (1.18 * 3.1416 * 40320 * 1.38 : ℝ) ≤ 4e5 := by norm_num
          have hx : 0 ≤ ((abs (T)) + 22) ^ 3 * Real.exp (π * ((abs (T)) + 10) / 2) := by positivity
          calc 1.18 * 3.1416 * 40320 * ((abs (T)) + 22) * Real.exp (π * ((abs (T)) + 10) / 2) *
                (1.38 * ((abs (T)) + 22) ^ 2)
              = (1.18 * 3.1416 * 40320 * 1.38) * (((abs (T)) + 22) ^ 3 * Real.exp (π * ((abs (T)) + 10) / 2)) := by
                ring
            _ ≤ 4e5 * (((abs (T)) + 22) ^ 3 * Real.exp (π * ((abs (T)) + 10) / 2)) :=
                mul_le_mul_of_nonneg_right this hx
            _ = _ := by ring
  · refine (growth_right_fact (by linarith)).trans ?_
    have h3 : ‖w‖ * ‖w - 1‖ / w.re ≤ ((abs (T)) + 22) * ((abs (T)) + 22) / (1 / 4) :=
      div_le_div₀ (by positivity) (mul_le_mul hwn hw1 (norm_nonneg _) (by positivity)) (by norm_num) h
    have : ‖w‖ + ‖w‖ * ‖w - 1‖ / w.re ≤ 5 * ((abs (T)) + 22) ^ 2 := by nlinarith
    refine this.trans ?_
    have : 5 * ((abs (T)) + 22) ^ 2 ≤ 4e5 * ((abs (T)) + 22) ^ 3 := by
      have h22 : (22:ℝ) ≤ (abs (T)) + 22 := by linarith
      nlinarith [sq_nonneg ((abs (T)) + 22)]
    linarith

/-! ## `ζ` on `ℜs = 2` and `ζ'/ζ` on `ℜs = 3/2` via the trivial character -/

theorem log_Bz_le (T : ℝ) : Real.log (Bz T / 0.355) ≤ 2 + 37 + 2.6 * (abs (T)) := by
  have hT0 := abs_nonneg T
  have e : Bz T / 0.355 = (4e5 / 0.355) * ((abs (T)) + 22) ^ 3 * Real.exp (π * ((abs (T)) + 10) / 2) := by
    unfold Bz; ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_pow]
  have h1 : Real.log (4e5 / 0.355) ≤ 13.94 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    have e13 : Real.exp 13.94 = Real.exp 1 ^ 13 * Real.exp 0.94 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h094 : 2.5588 ≤ Real.exp 0.94 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.94) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
    rw [e13]
    have : (2.7182818283 : ℝ) ^ 13 ≤ Real.exp 1 ^ 13 := pow_le_pow_left₀ (by norm_num) h.le 13
    nlinarith [pow_pos (Real.exp_pos 1) 13]
  have h2 : Real.log ((abs (T)) + 22) ≤ Real.log 22 + (abs (T)) / 22 := by
    have : Real.log ((abs (T)) + 22) - Real.log 22 ≤ (abs (T)) / 22 := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((abs (T)) + 22) / 22 by positivity)
      linarith [show ((abs (T)) + 22) / 22 - 1 = (abs (T)) / 22 by ring]
    linarith
  have h22 : Real.log 22 ≤ 3.0911 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    have e3 : Real.exp 3.0911 = Real.exp 1 ^ 3 * Real.exp 0.0911 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h09 : 1.09537 ≤ Real.exp 0.0911 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0911) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
    rw [e3]
    have : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h.le 3
    nlinarith [pow_pos (Real.exp_pos 1) 3]
  have hpi := Real.pi_lt_d4
  push_cast
  nlinarith

theorem zetaF_ne_zero_right {s : ℂ} (hs : 1 < s.re) : zetaF s ≠ 0 := by
  have hne : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  rw [zetaF_of_ne_fact hne]
  exact mul_ne_zero (sub_ne_zero.2 hne) (riemannZeta_ne_zero_of_one_lt_re hs)

theorem zetaF_ne_zero_strip {s : ℂ} (h1 : -1 < s.re) (h2 : s.re < 0) : zetaF s ≠ 0 := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at h2; simp at h2
  have hs1 : s ≠ 1 := by intro h; rw [h] at h2; simp at h2; linarith
  rw [zetaF_left_eq hs0 (by linarith)]
  have hre1 : (1 - s).re = 1 - s.re := by simp
  refine mul_ne_zero (sub_ne_zero.2 hs1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    two_ne_zero ?_) ?_) ?_) (div_ne_zero (zetaF_ne_zero_right (by rw [hre1]; linarith)) (neg_ne_zero.2 hs0)))
  · rw [Complex.cpow_ne_zero_iff]; left
    exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  · apply Complex.Gamma_ne_zero
    intro m hm
    have := congrArg Complex.re hm
    rw [hre1] at this; simp at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  · rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have h := congrArg Complex.re hk
    simp at h
    -- `π s.re / 2 = k π`, so `s.re = 2k`
    have hk' : s.re = 2 * k := by
      have hp := Real.pi_pos
      field_simp at h
      nlinarith
    have hk1 : (k : ℝ) < 0 := by linarith
    have hk2 : -1 / 2 < (k : ℝ) := by linarith
    have : k < 0 := by exact_mod_cast hk1
    have : -1 < k := by
      have : (-1 : ℝ) < k := by linarith
      exact_mod_cast this
    omega

theorem zetaF_center_lt (T : ℝ) : ‖zetaF (2 + T * I)‖ < Bz T := by
  have h1 : ‖(2 : ℂ) + T * I‖ ≤ (abs (T)) + 2 := by
    have h := norm_add_le (2:ℂ) ((T:ℂ) * I)
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs] at h
    linarith
  have h2 : ‖(2 : ℂ) + T * I - 1‖ ≤ (abs (T)) + 1 := by
    have e : (2:ℂ) + T * I - 1 = (1:ℂ) + T * I := by ring
    rw [e]
    have h := norm_add_le (1:ℂ) ((T:ℂ) * I)
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs] at h
    norm_num at h
    linarith
  have h7 : ((abs (T)) + 2) + ((abs (T)) + 2) * ((abs (T)) + 1) / (2:ℝ) ≤ 4e5 * ((abs (T)) + 22) ^ 3 := by
    have hT := abs_nonneg T
    have hp : (0:ℝ) < (abs (T)) + 22 := by linarith
    have hs := sq_abs T
    nlinarith [pow_pos hp 3, sq_nonneg ((abs (T)) + 22), sq_nonneg ((abs (T)))]
  have hb := growth_right_fact (s := (2 : ℂ) + T * I) (by simp)
  have hre : ((2 : ℂ) + T * I).re = 2 := by simp
  rw [hre] at hb
  have h5 : ‖(2 : ℂ) + T * I‖ * ‖(2 : ℂ) + T * I - 1‖ / (2:ℝ) ≤ ((abs (T)) + 2) * ((abs (T)) + 1) / (2:ℝ) := by
    apply div_le_div_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (by norm_num)
  have h6 : ‖(2 : ℂ) + T * I‖ + ‖(2 : ℂ) + T * I‖ * ‖(2 : ℂ) + T * I - 1‖ / (2:ℝ) ≤
      ((abs (T)) + 2) + ((abs (T)) + 2) * ((abs (T)) + 1) / (2:ℝ) := by
    have := add_le_add h1 h5
    simpa using this
  have h4 : ‖(2 : ℂ) + T * I‖ + ‖(2 : ℂ) + T * I‖ * ‖(2 : ℂ) + T * I - 1‖ / (2:ℝ) ≤
      4e5 * ((abs (T)) + 22) ^ 3 := h6.trans h7
  have hlt : 4e5 * ((abs (T)) + 22) ^ 3 < Bz T := by
    unfold Bz
    have hE : 1 < Real.exp (π * ((abs (T)) + 10) / 2) := Real.one_lt_exp_iff.mpr (by positivity)
    have h0 : 0 < 4e5 * ((abs (T)) + 22) ^ 3 := by positivity
    nlinarith
  exact lt_of_le_of_lt (hb.trans h4) hlt

theorem ldz_zeta : LDZ zetaF Bz 2 :=
  ⟨differentiable_zetaF_fact, center_ge_fact, zetaF_center_lt,
   fun T w hw => norm_zetaF_le_Bz T hw, one_le_Bz, fun T T' h => Bz_mono h, log_Bz_le,
   by norm_num, fun s h1 h2 => zetaF_ne_zero_strip h1 h2,
   fun s h => zetaF_ne_zero_right h⟩

theorem norm_logDeriv_zeta_left (y : ℝ) :
    ‖logDeriv zetaF (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
      Real.log (Bz y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (Bz y / 0.355) :=
  norm_logDeriv_leftD ldz_zeta y

theorem solution :
    (∀ T : ℝ, Real.log (Bz T / 0.355) ≤ 2 + 37 + 2.6 * (abs (T))) ∧
    (∀ s : ℂ, -1 < s.re → s.re < 0 → zetaF s ≠ 0) ∧
    (∀ y : ℝ, ‖logDeriv zetaF (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
      Real.log (Bz y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (Bz y / 0.355)) ∧
    (∀ T : ℝ, ∀ w ∈ Metric.closedBall (2 + T * I) 10, ‖zetaF w‖ ≤ Bz T) :=
  ⟨log_Bz_le, fun s h1 h2 => zetaF_ne_zero_strip h1 h2, norm_logDeriv_zeta_left,
    fun T w hw => norm_zetaF_le_Bz T hw⟩
