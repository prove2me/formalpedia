-- Prove2me | solution 1 for GoldenRatioVI.iterates_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:04:26.487235+00:00
-- url     : https://prove2.me/submissions/05bc77d6-5e64-4fab-a67a-aad4e0cbe89c

import Mathlib
import Definitions.hex_a2.hex_71.Def_GoldenRatioVI_IsProperConvexLsc
import Definitions.hex_bc.hex_57.Def_GoldenRatioVI_IsMonotoneOn
import Definitions.hex_6d.hex_84.Def_GoldenRatioVI_IsVISolution
import Definitions.hex_53.hex_0f.Def_GoldenRatioVI_IsEGRAALRun

open scoped RealInnerProductSpace
open Filter Topology

namespace GoldenRatioVI.GRLibPort

noncomputable def rho (ϕ : ℝ) : ℝ := 1 / ϕ + 1 / ϕ ^ 2

noncomputable def psi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → ℝ) (F : E → E) (u v : E) : ℝ :=
  ⟪F u, v - u⟫ + g v - g u

structure RunP {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : Set E) (g : E → ℝ) (F : E → E) (ϕ lamBar : ℝ)
    (z zbar : ℕ → E) (lam theta : ℕ → ℝ) : Prop where
  one_lt_phi : 1 < ϕ
  phi_le_goldenRatio : ϕ ≤ Real.goldenRatio
  lamBar_pos : 0 < lamBar
  lam_zero_pos : 0 < lam 0
  zbar_zero : zbar 0 = z 1
  theta_zero : theta 0 = 1
  step_of_eq : ∀ k : ℕ, F (z (k + 1)) = F (z k) → lam (k + 1) = min (rho ϕ * lam k) lamBar
  step_of_ne : ∀ k : ℕ, F (z (k + 1)) ≠ F (z k) →
    lam (k + 1) = min (min (rho ϕ * lam k)
      (ϕ * theta k / (4 * lam k) * (‖z (k + 1) - z k‖ ^ 2 / ‖F (z (k + 1)) - F (z k)‖ ^ 2)))
      lamBar
  zbar_succ : ∀ k : ℕ, zbar (k + 1) = (1 / ϕ) • ((ϕ - 1) • z (k + 1) + zbar k)
  prox_step : ∀ k : ℕ, IsProx D (fun x => lam (k + 1) * g x)
    (zbar (k + 1) - lam (k + 1) • F (z (k + 1))) (z (k + 2))
  theta_succ : ∀ k : ℕ, theta (k + 1) = lam (k + 1) / lam k * ϕ

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Set E} {g : E → ℝ} {F : E → E} {ϕ lamBar : ℝ} {z zbar : ℕ → E} {lam theta : ℕ → ℝ}

theorem toRunP {lam0 : ℝ} (hphi : 1 < ϕ) (hphiG : ϕ ≤ Real.goldenRatio) (hlam0 : 0 < lam0)
    (hlbar : 0 < lamBar) (hrun : IsEGRAALRun D g F ϕ lam0 lamBar z zbar lam theta) :
    RunP D g F ϕ lamBar z zbar lam theta := by
  obtain ⟨h0, hl0, ht0, hk⟩ := hrun
  refine ⟨hphi, hphiG, hlbar, by rw [hl0]; exact hlam0, h0, ht0, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hf
    have := (hk (k + 1) (by omega)).1
    simp only [Nat.add_sub_cancel] at this
    rw [this, egraalStep, if_pos hf]; rfl
  · intro k hf
    have := (hk (k + 1) (by omega)).1
    simp only [Nat.add_sub_cancel] at this
    rw [this, egraalStep, if_neg hf]; rfl
  · intro k
    have := (hk (k + 1) (by omega)).2.1
    simp only [Nat.add_sub_cancel] at this
    rw [this, one_div]
  · intro k
    exact (hk (k + 1) (by omega)).2.2.1
  · intro k
    have := (hk (k + 1) (by omega)).2.2.2
    simpa only [Nat.add_sub_cancel] using this

theorem run_pos (h : RunP D g F ϕ lamBar z zbar lam theta) :
    ∀ k, 0 < lam k ∧ 0 < theta k := by
  have hp : 0 < ϕ := by linarith [h.one_lt_phi]
  have hr : 0 < rho ϕ := by dsimp [rho]; positivity
  intro k
  induction k with
  | zero => exact ⟨h.lam_zero_pos, by rw [h.theta_zero]; norm_num⟩
  | succ k ih =>
    have hl : 0 < lam (k+1) := by
      by_cases hf : F (z (k+1)) = F (z k)
      · rw [h.step_of_eq k hf]; exact lt_min (mul_pos hr ih.1) h.lamBar_pos
      · have hz : z (k+1)-z k ≠ 0 := by intro he; exact hf (congrArg F (sub_eq_zero.mp he))
        have hFn : F (z (k+1))-F (z k) ≠ 0 := sub_ne_zero.mpr hf
        rw [h.step_of_ne k hf]
        exact lt_min (lt_min (mul_pos hr ih.1)
          (mul_pos (div_pos (mul_pos hp ih.2) (by linarith [ih.1]))
            (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hz))
              (sq_pos_of_pos (norm_pos_iff.mpr hFn))))) h.lamBar_pos
    exact ⟨hl, by rw [h.theta_succ]; exact mul_pos (div_pos hl ih.1) hp⟩

theorem run_estimates (h : RunP D g F ϕ lamBar z zbar lam theta) (k : ℕ) :
    theta (k+1) ≤ 1+1/ϕ ∧
      4*(lam (k+1))^2*‖F (z (k+1))-F (z k)‖^2 ≤
        theta (k+1)*theta k*‖z (k+1)-z k‖^2 := by
  have hp : 0 < ϕ := by linarith [h.one_lt_phi]
  have hpos := run_pos h
  have hlk : 0 < lam k := (hpos k).1
  have hln : 0 < lam (k+1) := (hpos (k+1)).1
  have htk : 0 < theta k := (hpos k).2
  have htn : 0 < theta (k+1) := (hpos (k+1)).2
  have hl : lam (k+1) ≤ rho ϕ*lam k := by
    by_cases hf : F (z (k+1)) = F (z k)
    · rw [h.step_of_eq k hf]; exact min_le_left _ _
    · rw [h.step_of_ne k hf]; exact (min_le_left _ _).trans (min_le_left _ _)
  constructor
  · rw [h.theta_succ]
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ (hpos k).1).mpr hl) hp.le
    have hrr : rho ϕ * ϕ = 1 + 1/ϕ := by dsimp [rho]; field_simp
    linarith
  · by_cases hf : F (z (k+1)) = F (z k)
    · simp only [hf, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      positivity
    · have hFn : 0 < ‖F (z (k+1))-F (z k)‖^2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hf))
      have hmid : lam (k+1) ≤ ϕ*theta k/(4*lam k) *
          (‖z (k+1)-z k‖^2/‖F (z (k+1))-F (z k)‖^2) := by
        rw [h.step_of_ne k hf]; exact (min_le_left _ _).trans (min_le_right _ _)
      have hh := mul_le_mul_of_nonneg_right hmid
        (show 0 ≤ 4*lam (k+1)*‖F (z (k+1))-F (z k)‖^2 by positivity)
      rw [h.theta_succ]
      have e1 : ϕ*theta k/(4*lam k) * (‖z (k+1)-z k‖^2/‖F (z (k+1))-F (z k)‖^2) *
          (4*lam (k+1)*‖F (z (k+1))-F (z k)‖^2) =
          lam (k+1)/lam k*ϕ*theta k*‖z (k+1)-z k‖^2 := by
        have hFne : ‖F (z (k+1))-F (z k)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hf)
        field_simp
      nlinarith

theorem theta_le (h : RunP D g F ϕ lamBar z zbar lam theta) (k : ℕ) :
    theta k ≤ max 1 (1+1/ϕ) := by
  cases k with
  | zero => rw [h.theta_zero]; exact le_max_left _ _
  | succ k => exact (run_estimates h k).1.trans (le_max_right _ _)

theorem lam_le (h : RunP D g F ϕ lamBar z zbar lam theta) (k : ℕ) :
    lam k ≤ max (lam 0) lamBar := by
  cases k with
  | zero => exact le_max_left _ _
  | succ k =>
    have hh : lam (k+1) ≤ lamBar := by
      by_cases hf : F (z (k+1)) = F (z k)
      · rw [h.step_of_eq k hf]; exact min_le_right _ _
      · rw [h.step_of_ne k hf]; exact min_le_right _ _
    exact hh.trans (le_max_right _ _)

theorem cross_term (h : RunP D g F ϕ lamBar z zbar lam theta) (k : ℕ) (hk : 1 ≤ k) :
    2*lam k*⟪F (z k)-F (z (k-1)),z k-z (k+1)⟫ ≤
      theta k/2*‖z (k+1)-z k‖^2 + theta (k-1)/2*‖z k-z (k-1)‖^2 := by
  have hpos := run_pos h
  have htk : 0 < theta k := (hpos k).2
  have htp : 0 < theta (k-1) := (hpos (k-1)).2
  have hkm : k-1+1=k := by omega
  have hest := run_estimates h (k-1)
  simp only [hkm] at hest
  have hs := sq_nonneg ‖(2*lam k) • (F (z k)-F (z (k-1))) + theta k • (z (k+1)-z k)‖
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs] at hs
  have hsgn : ⟪F (z k)-F (z (k-1)),z k-z (k+1)⟫ =
      -⟪F (z k)-F (z (k-1)),z (k+1)-z k⟫ := by
    rw [← neg_sub (z (k+1)), inner_neg_right]
  rw [hsgn]
  nlinarith [hest.2]

theorem norm_segment (a b w : E) (t : ℝ) :
    ‖(1-t) • a + t • b - w‖^2 = ‖a-w‖^2 +
      2*t*⟪a-w,b-a⟫ + t^2*‖b-a‖^2 := by
  have he : (1-t) • a+t • b-w = (a-w)+t • (b-a) := by module
  rw [he, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

theorem scaled_prox (hc : ConvexOn ℝ D g) (a : ℝ) (ha : 0 < a) (w b : E)
    (hprox : IsProx D (fun x => a * g x) w b) :
    b ∈ D ∧ ∀ x ∈ D, a * (g b - g x) ≤ ⟪b-w,x-b⟫ := by
  refine ⟨hprox.1, ?_⟩
  intro x hx
  by_contra hn
  set Dd : ℝ := a*(g b-g x)-⟪b-w,x-b⟫ with hDd
  have hD : 0 < Dd := by rw [hDd]; linarith
  set S : ℝ := ‖x-b‖^2 with hSd
  have hS : 0 ≤ S := sq_nonneg _
  set t : ℝ := min 1 (Dd/(S+1)) with htd'
  have ht : 0 < t := lt_min zero_lt_one (div_pos hD (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htd : t*(S+1) ≤ Dd := (le_div_iff₀ (by positivity : 0 < S+1)).mp (min_le_right _ _)
  have hmem : (1-t) • b + t • x ∈ D := hc.1 hprox.1 hx (by linarith) ht.le (by ring)
  have hcv := hc.2 hprox.1 hx (show 0 ≤ 1-t by linarith) ht.le (by ring : 1-t+t=1)
  simp only [smul_eq_mul] at hcv
  have hcv' := mul_le_mul_of_nonneg_left hcv ha.le
  have hm := hprox.2 _ hmem
  simp only at hm
  rw [norm_segment] at hm
  have hineq : t*Dd ≤ t^2*S/2 := by rw [hDd, hSd]; nlinarith [hm]
  have hdle : Dd ≤ t*S/2 := by nlinarith
  nlinarith

theorem zbar_identity (h : RunP D g F ϕ lamBar z zbar lam theta) (u : E) (k : ℕ) :
    ‖z (k + 1) - u‖ ^ 2 =
      ϕ / (ϕ - 1) * ‖zbar (k + 1) - u‖ ^ 2 - 1 / (ϕ - 1) * ‖zbar k - u‖ ^ 2
        + 1 / ϕ * ‖z (k + 1) - zbar k‖ ^ 2 := by
  have hp : ϕ ≠ 0 := by linarith [h.one_lt_phi]
  have hp1 : ϕ-1 ≠ 0 := by linarith [h.one_lt_phi]
  rw [h.zbar_succ]
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_comm (zbar k) (z (k+1)), real_inner_comm u (z (k+1)),
    real_inner_comm u (zbar k)]
  field_simp
  ring

theorem tail_dom (hc : ConvexOn ℝ D g) (h : RunP D g F ϕ lamBar z zbar lam theta)
    (k : ℕ) (hk : 2 ≤ k) : z k ∈ D := by
  have := (h.prox_step (k-2)).1
  simpa only [show k-2+2=k by omega] using this

theorem energy_local (hc : ConvexOn ℝ D g) (hF : IsMonotoneOn D F)
    (h : RunP D g F ϕ lamBar z zbar lam theta)
    (u : E) (hu : u ∈ D) (k : ℕ) (hk : 2 ≤ k) :
    ϕ / (ϕ - 1) * ‖zbar (k + 1) - u‖ ^ 2 + theta k / 2 * ‖z (k + 1) - z k‖ ^ 2
        + 2 * lam k * psi g F u (z k) ≤
      ϕ / (ϕ - 1) * ‖zbar k - u‖ ^ 2 + theta (k - 1) / 2 * ‖z k - z (k - 1)‖ ^ 2
        - theta k * ‖z k - zbar k‖ ^ 2 := by
  have hp : 0 < ϕ := by linarith [h.one_lt_phi]
  have hp1 : ϕ-1 ≠ 0 := by linarith [h.one_lt_phi]
  have hpos := run_pos h
  have hlk : 0 < lam k := (hpos k).1
  have hlp : 0 < lam (k-1) := (hpos (k-1)).1
  have htk : 0 < theta k := (hpos k).2
  have htp : 0 < theta (k-1) := (hpos (k-1)).2
  have hkm : k-1+1=k := by omega
  have hkmm : k-2+1=k-1 := by omega
  have hkm2 : k-2+2=k := by omega
  have hkn : k-1+2=k+1 := by omega
  have proxnow := scaled_prox hc (lam k) hlk (zbar k-lam k • F (z k)) (z (k+1))
    (by simpa only [hkm,hkn] using h.prox_step (k-1))
  have proxprev := scaled_prox hc (lam (k-1)) hlp
    (zbar (k-1)-lam (k-1) • F (z (k-1))) (z k)
    (by simpa only [hkmm,hkm2] using h.prox_step (k-2))
  have hprox1 := proxnow.2 u hu
  have hprox2 := mul_le_mul_of_nonneg_left (proxprev.2 (z (k+1)) proxnow.1)
    (div_nonneg hlk.le hlp.le)
  have htdef : theta k = lam k/lam (k-1)*ϕ := by simpa only [hkm] using h.theta_succ (k-1)
  have hbdef : zbar k = (1/ϕ) • ((ϕ-1) • z k+zbar (k-1)) := by
    simpa only [hkm] using h.zbar_succ (k-1)
  have hscale : (lam k/lam (k-1)) • (z k-zbar (k-1)) = theta k • (z k-zbar k) := by
    have hv : ϕ • (z k-zbar k) = z k-zbar (k-1) := by
      rw [smul_sub, hbdef, smul_smul]
      simp only [one_div, mul_inv_cancel₀ hp.ne', one_smul]
      module
    rw [htdef, mul_smul, hv]
  have hprox2' : lam k*(g (z k)-g (z (k+1))) ≤
      theta k*⟪z k-zbar k,z (k+1)-z k⟫ + lam k*⟪F (z (k-1)),z (k+1)-z k⟫ := by
    have hv : (lam k/lam (k-1)) • (z k-(zbar (k-1)-lam (k-1) • F (z (k-1)))) =
        theta k • (z k-zbar k)+lam k • F (z (k-1)) := by
      rw [show z k-(zbar (k-1)-lam (k-1) • F (z (k-1))) =
        (z k-zbar (k-1))+lam (k-1) • F (z (k-1)) by abel,
        smul_add, smul_smul, div_mul_cancel₀ _ hlp.ne', hscale]
    rw [← real_inner_smul_left, hv, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, ← mul_assoc, div_mul_cancel₀ _ hlp.ne'] at hprox2
    exact hprox2
  have hmon := hF (z k) proxprev.1 u hu
  have hsum : lam k*psi g F u (z k) ≤
      ⟪z (k+1)-zbar k,u-z (k+1)⟫ + theta k*⟪z k-zbar k,z (k+1)-z k⟫ +
        lam k*⟪F (z k)-F (z (k-1)),z k-z (k+1)⟫ := by
    have hm := mul_nonneg hlk.le hmon
    simp only [sub_sub, inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left,
      psi] at hprox1 hprox2' hm ⊢
    nlinarith
  have hest := run_estimates h (k-1)
  simp only [hkm] at hest
  have hyoung := cross_term h k (by omega)
  have hc1 : 2*⟪z (k+1)-zbar k,u-z (k+1)⟫ =
      ‖zbar k-u‖^2-‖z (k+1)-u‖^2-‖z (k+1)-zbar k‖^2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
    simp only [real_inner_comm u (z (k+1)), real_inner_comm u (zbar k),
      real_inner_comm (zbar k) (z (k+1))]
    ring
  have hc2 : 2*⟪z k-zbar k,z (k+1)-z k⟫ =
      ‖z (k+1)-zbar k‖^2-‖z (k+1)-z k‖^2-‖z k-zbar k‖^2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
    simp only [real_inner_comm (zbar k) (z (k+1)), real_inner_comm (z k) (z (k+1)),
      real_inner_comm (zbar k) (z k)]
    ring
  have hz := zbar_identity h u k
  have hcoeff : ϕ/(ϕ-1) = 1+1/(ϕ-1) := by field_simp; ring
  have hneg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hest.1)
    (sq_nonneg ‖z (k+1)-zbar k‖)
  nlinarith

theorem psi_nonneg {u v : E} (hu : IsVISolution D g F u) (hv : v ∈ D) : 0 ≤ psi g F u v := by
  have hh := hu.2 v hv
  dsimp [psi]; linarith

noncomputable def energy (ϕ : ℝ) (z zbar : ℕ → E) (theta : ℕ → ℝ) (u : E) (n : ℕ) : ℝ :=
  ϕ/(ϕ-1)*‖zbar (n+2)-u‖^2+theta (n+1)/2*‖z (n+2)-z (n+1)‖^2

theorem energy_facts (hc : ConvexOn ℝ D g)
    (hF : IsMonotoneOn D F) (h : RunP D g F ϕ lamBar z zbar lam theta)
    (u : E) (hu : IsVISolution D g F u) :
    (∀ n,0 ≤ energy ϕ z zbar theta u n) ∧
    (∀ n,energy ϕ z zbar theta u (n+1)+theta (n+2)*‖z (n+2)-zbar (n+2)‖^2 ≤
      energy ϕ z zbar theta u n) := by
  have hp : 0 < ϕ := by linarith [h.one_lt_phi]
  have hp1 : 0 < ϕ-1 := by linarith [h.one_lt_phi]
  have hpos := run_pos h
  constructor
  · intro n; dsimp [energy]
    exact add_nonneg (mul_nonneg (div_nonneg hp.le hp1.le) (sq_nonneg _))
      (mul_nonneg (div_nonneg (hpos (n+1)).2.le (by norm_num)) (sq_nonneg _))
  · intro n
    have hh := energy_local hc hF h u hu.1 (n+2) (by omega)
    have hn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hpos (n+2)).1.le)
      (psi_nonneg hu (tail_dom hc h (n+2) (by omega)))
    simp only [show n+2-1=n+1 by omega] at hh
    dsimp [energy]
    have e1 : n+1+2 = n+2+1 := by omega
    have e2 : n+1+1 = n+2 := by omega
    rw [e1, e2]
    linarith

theorem energy_anti (hc : ConvexOn ℝ D g)
    (hF : IsMonotoneOn D F) (h : RunP D g F ϕ lamBar z zbar lam theta)
    (u : E) (hu : IsVISolution D g F u) : Antitone (energy ϕ z zbar theta u) := by
  obtain ⟨_,he⟩ := energy_facts hc hF h u hu
  have ht := fun k => (run_pos h k).2
  exact antitone_nat_of_succ_le (fun n => by
    have hh := he n; have hh' := mul_nonneg (ht (n+2)).le (sq_nonneg ‖z (n+2)-zbar (n+2)‖)
    linarith)

theorem run_bounded (hc : ConvexOn ℝ D g)
    (hF : IsMonotoneOn D F) (h : RunP D g F ϕ lamBar z zbar lam theta)
    (u : E) (hu : IsVISolution D g F u) :
    Bornology.IsBounded (Set.range zbar) ∧ Bornology.IsBounded (Set.range z) := by
  have hp : 0 < ϕ := by linarith [h.one_lt_phi]
  have hp1 : 0 < ϕ-1 := by linarith [h.one_lt_phi]
  have hA : 0 < ϕ/(ϕ-1) := div_pos hp hp1
  obtain ⟨he0,he⟩ := energy_facts hc hF h u hu
  have ht := fun k => (run_pos h k).2
  have hanti := energy_anti hc hF h u hu
  let R := Real.sqrt (energy ϕ z zbar theta u 0 / (ϕ/(ϕ-1)))
  have hR : ∀ n,‖zbar (n+2)-u‖ ≤ R := by
    intro n
    apply (Real.le_sqrt (norm_nonneg _) (div_nonneg (he0 0) hA.le)).mpr
    apply (le_div_iff₀ hA).mpr
    have hh := hanti (show 0 ≤ n by omega)
    have hn := mul_nonneg (div_nonneg (ht (n+1)).le (by norm_num : (0:ℝ) ≤ 2))
      (sq_nonneg ‖z (n+2)-z (n+1)‖)
    dsimp [energy] at hh ⊢
    nlinarith
  let B := max (max ‖zbar 0‖ ‖zbar 1‖) (R+‖u‖)
  have hb : ∀ n,‖zbar n‖ ≤ B := by
    intro n
    by_cases hn : n < 2
    · interval_cases n
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
    · have hh := hR (n-2)
      rw [show n-2+2=n by omega] at hh
      calc ‖zbar n‖ ≤ ‖zbar n-u‖+‖u‖ := by simpa using norm_add_le (zbar n-u) u
           _ ≤ R+‖u‖ := by linarith
           _ ≤ B := le_max_right _ _
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨B, by rintro _ ⟨k,rfl⟩; exact hb k⟩, ?_⟩
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max ‖z 0‖ ((ϕ*B+B)/(ϕ-1)),?_⟩
  rintro _ ⟨k,rfl⟩
  cases k with
  | zero => exact le_max_left _ _
  | succ k =>
    have hv : (ϕ-1) • z (k+1) = ϕ • zbar (k+1)-zbar k := by
      rw [h.zbar_succ,smul_smul]
      simp only [one_div,mul_inv_cancel₀ hp.ne',one_smul]; abel
    have hh := norm_sub_le (ϕ • zbar (k+1)) (zbar k)
    rw [← hv,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hp,abs_of_pos hp1] at hh
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ hp1).mpr
    nlinarith [hb (k+1),hb k]

/-- `θ_k ‖z^k − z̄^k‖ → 0` (no Lipschitz hypothesis). -/
theorem theta_resid (hc : ConvexOn ℝ D g)
    (hF : IsMonotoneOn D F) (h : RunP D g F ϕ lamBar z zbar lam theta)
    (u : E) (hu : IsVISolution D g F u) :
    Tendsto (fun k => theta k * ‖z k - zbar k‖) atTop (𝓝 0) := by
  obtain ⟨he0,he⟩ := energy_facts hc hF h u hu
  have hanti := energy_anti hc hF h u hu
  have hpos := run_pos h
  let V := energy ϕ z zbar theta u
  let U := max 1 (1+1/ϕ)
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlim := tendsto_atTop_ciInf hanti
    (show BddBelow (Set.range V) from ⟨0,by rintro _ ⟨n,rfl⟩; exact he0 n⟩)
  have hd : Tendsto (fun n => U*(V n-V (n+1))) atTop (𝓝 0) := by
    simpa using (hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))).const_mul U
  have hs : Tendsto (fun n => (theta (n+2)*‖z (n+2)-zbar (n+2)‖)^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) hd
    have hh := he n
    have ht := theta_le h (n+2)
    have h0 := (hpos (n+2)).2
    have hq := mul_nonneg h0.le (sq_nonneg ‖z (n+2)-zbar (n+2)‖)
    have : (theta (n+2)*‖z (n+2)-zbar (n+2)‖)^2 =
        theta (n+2) * (theta (n+2)*‖z (n+2)-zbar (n+2)‖^2) := by ring
    rw [this]
    have hVd : theta (n+2)*‖z (n+2)-zbar (n+2)‖^2 ≤ V n - V (n+1) := by
      dsimp [V]; linarith
    calc theta (n+2) * (theta (n+2)*‖z (n+2)-zbar (n+2)‖^2)
        ≤ U * (theta (n+2)*‖z (n+2)-zbar (n+2)‖^2) := mul_le_mul_of_nonneg_right ht hq
      _ ≤ U*(V n-V (n+1)) := mul_le_mul_of_nonneg_left hVd hU.le
  have hn : Tendsto (fun n => |theta (n+2)*‖z (n+2)-zbar (n+2)‖|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hs.sqrt
  have hn' : Tendsto (fun n => theta (n+2)*‖z (n+2)-zbar (n+2)‖) atTop (𝓝 0) := by
    refine (tendsto_congr (fun n => ?_)).mp hn
    exact abs_of_nonneg (mul_nonneg (hpos (n+2)).2.le (norm_nonneg _))
  exact (tendsto_add_atTop_iff_nat 2).mp hn'

theorem residual_limit (hc : ConvexOn ℝ D g)
    (hF : IsMonotoneOn D F) (h : RunP D g F ϕ lamBar z zbar lam theta)
    (u : E) (hu : IsVISolution D g F u) (c : ℝ) (hcpos : 0 < c) (hct : ∀ k, c ≤ theta k) :
    Tendsto (fun k => z k-zbar k) atTop (𝓝 0) ∧
    Tendsto (fun k => z (k+1)-z k) atTop (𝓝 0) := by
  have hr0 := theta_resid hc hF h u hu
  have hn : Tendsto (fun k => ‖z k-zbar k‖) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k => theta k * ‖z k - zbar k‖ / c) atTop (𝓝 0) := by
      simpa using hr0.div_const c
    apply squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h2
    exact (le_div_iff₀ hcpos).mpr (by nlinarith [hct k, norm_nonneg (z k - zbar k)])
  have hr : Tendsto (fun k => z k-zbar k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hn
  refine ⟨hr,?_⟩
  have ht : Tendsto (fun k => ϕ • (z (k+1)-zbar (k+1))-(z k-zbar k)) atTop (𝓝 0) := by
    simpa using ((hr.comp (tendsto_add_atTop_nat 1)).const_smul ϕ).sub hr
  convert ht using 1
  funext k
  rw [smul_sub,h.zbar_succ,smul_smul]
  have hp : ϕ ≠ 0 := by linarith [h.one_lt_phi]
  simp only [one_div,mul_inv_cancel₀ hp,one_smul]
  module

theorem lsc_limit (hlsc : LowerSemicontinuous (extVal D g)) {x : ℕ → E} {r : ℕ → ℝ}
    {xs : E} {ρ : ℝ} (hxD : ∀ i, x i ∈ D) (hle : ∀ i, g (x i) ≤ r i)
    (hx : Tendsto x atTop (𝓝 xs)) (hr : Tendsto r atTop (𝓝 ρ)) :
    xs ∈ D ∧ g xs ≤ ρ := by
  have hh : extVal D g xs ≤ (ρ : EReal) :=
    hlsc.isClosed_epigraph.mem_of_tendsto (hx.prodMk_nhds (EReal.tendsto_coe.mpr hr))
      (Eventually.of_forall fun i => by
        show extVal D g (x i) ≤ (r i : EReal)
        unfold extVal
        rw [if_pos (hxD i)]
        exact EReal.coe_le_coe_iff.mpr (hle i))
  by_cases hm : xs ∈ D
  · unfold extVal at hh
    rw [if_pos hm] at hh
    exact ⟨hm, EReal.coe_le_coe_iff.mp hh⟩
  · unfold extVal at hh
    rw [if_neg hm] at hh
    exact absurd hh (by simp)

theorem cluster_solution (hg : IsProperConvexLsc D g)
    (hF : IsMonotoneOn D F) (hLip : LocallyLipschitzOn D F)
    (h : RunP D g F ϕ lamBar z zbar lam theta)
    (u : E) (hu : IsVISolution D g F u) (c : ℝ) (hc : 0 < c)
    (hcl : ∀ k, c ≤ lam k) (hct : ∀ k, c ≤ theta k)
    (κ : ℕ → ℕ) (hκ : Tendsto κ atTop atTop)
    (hk : ∀ i,2 ≤ κ i) (xs : E) (hz : Tendsto (z ∘ κ) atTop (𝓝 xs)) :
    IsVISolution D g F xs := by
  have hcv := hg.2.1
  have hpos := run_pos h
  obtain ⟨hr,hd⟩ := residual_limit hcv hF h u hu c hc hct
  obtain ⟨he0,he⟩ := energy_facts hcv hF h u hu
  have hanti := energy_anti hcv hF h u hu
  have hpsi (k : ℕ) (hk : 2 ≤ k) : 2*c*psi g F u (z k) ≤ energy ϕ z zbar theta u 0 := by
    have hp := psi_nonneg hu (tail_dom hcv h k hk)
    have hh := energy_local hcv hF h u hu.1 k hk
    have hh0 := he0 (k-1)
    have hm := hanti (show 0 ≤ k-2 by omega)
    have hn := mul_nonneg (hpos k).2.le (sq_nonneg ‖z k-zbar k‖)
    have hl := mul_le_mul_of_nonneg_right (hcl k) hp
    dsimp [energy] at hh0 hm ⊢
    rw [show k-1+2=k+1 by omega,show k-1+1=k by omega] at hh0
    rw [show k-2+2=k by omega,show k-2+1=k-1 by omega] at hm
    linarith
  let C := energy ϕ z zbar theta u 0/(2*c)
  have hbound (i : ℕ) : g (z (κ i)) ≤ g u+C-⟪F u,z (κ i)-u⟫ := by
    have hh : psi g F u (z (κ i)) ≤ C := (le_div_iff₀ (show 0 < 2*c by positivity)).mpr (by
      simpa only [mul_assoc,mul_comm,mul_left_comm] using hpsi (κ i) (hk i))
    dsimp [psi] at hh
    linarith
  have hrlim : Tendsto (fun i => g u+C-⟪F u,z (κ i)-u⟫) atTop
      (𝓝 (g u+C-⟪F u,xs-u⟫)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.inner (hz.sub_const u))
  have hxsD : xs ∈ D :=
    (lsc_limit hg.2.2 (x := z ∘ κ) (fun i => tail_dom hcv h (κ i) (hk i)) hbound hz hrlim).1
  have hFlim : Tendsto (fun i => F (z (κ i))) atTop (𝓝 (F xs)) := by
    apply (hLip.continuousOn xs hxsD).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall (fun i =>
      tail_dom hcv h (κ i) (hk i))⟩
  have hnext : Tendsto (fun i => z (κ i+1)) atTop (𝓝 xs) := by
    convert (hd.comp hκ).add hz using 1 <;> simp
  have hw : Tendsto (fun i => z (κ i+1)-zbar (κ i)) atTop (𝓝 0) := by
    convert (hd.comp hκ).add (hr.comp hκ) using 1 <;> simp
  have hscaled : Tendsto (fun i => (1/lam (κ i)) • (z (κ i+1)-zbar (κ i))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
      (show Tendsto (fun i => ‖z (κ i+1)-zbar (κ i)‖/c) atTop (𝓝 0) by
        simpa using hw.norm.div_const c)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos zero_lt_one (hpos (κ i)).1),one_div]
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hc (hcl (κ i))
  refine ⟨hxsD,fun x hx => ?_⟩
  have hupper (i : ℕ) : g (z (κ i+1)) ≤
      g x+⟪(1/lam (κ i)) • (z (κ i+1)-zbar (κ i))+F (z (κ i)),x-z (κ i+1)⟫ := by
    have hki := hk i
    have hprox := scaled_prox hcv (lam (κ i)) (hpos (κ i)).1
      (zbar (κ i)-lam (κ i) • F (z (κ i))) (z (κ i+1))
      (by simpa only [show κ i-1+1=κ i by omega,show κ i-1+2=κ i+1 by omega] using
        h.prox_step (κ i-1))
    have hh := hprox.2 x hx
    have hl : 0 < lam (κ i) := (hpos (κ i)).1
    apply (mul_le_mul_iff_right₀ hl).mp
    simp only [inner_add_left,inner_sub_left,real_inner_smul_left] at hh ⊢
    field_simp
    nlinarith
  have hulim : Tendsto (fun i => g x+
      ⟪(1/lam (κ i)) • (z (κ i+1)-zbar (κ i))+F (z (κ i)),x-z (κ i+1)⟫) atTop
      (𝓝 (g x+⟪F xs,x-xs⟫)) := by
    simpa using tendsto_const_nhds.add ((hscaled.add hFlim).inner (tendsto_const_nhds.sub hnext))
  have hh := (lsc_limit hg.2.2 (x := fun i => z (κ i+1))
    (fun i => tail_dom hcv h (κ i+1) (by have := hk i; omega)) hupper hnext hulim).2
  linarith

/-- Main convergence, given uniform lower bounds on the stepsizes. -/
theorem converges_of_bounds (hg : IsProperConvexLsc D g)
    (hF : IsMonotoneOn D F) (hLip : LocallyLipschitzOn D F)
    (h : RunP D g F ϕ lamBar z zbar lam theta)
    (u : E) (hu : IsVISolution D g F u) (c : ℝ) (hc : 0 < c)
    (hcl : ∀ k, c ≤ lam k) (hct : ∀ k, c ≤ theta k) [FiniteDimensional ℝ E] :
    ∃ zs : E, IsVISolution D g F zs ∧ Tendsto z atTop (𝓝 zs) ∧ Tendsto zbar atTop (𝓝 zs) := by
  have hcv := hg.2.1
  have hb := (run_bounded hcv hF h u hu).2
  obtain ⟨xs,_,κ,hκ,hz⟩ := hb.isCompact_closure.tendsto_subseq (fun n =>
    subset_closure (show z (n+2) ∈ Set.range z from ⟨n+2,rfl⟩))
  have hκ2 : Tendsto (fun i => κ i+2) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp hκ.tendsto_atTop
  have hx := cluster_solution hg hF hLip h u hu c hc hcl hct
    (fun i => κ i+2) hκ2 (fun _ => by omega) xs hz
  obtain ⟨hr,hd⟩ := residual_limit hcv hF h u hu c hc hct
  have hpos := run_pos h
  let U := max 1 (1+1/ϕ)
  have hU : ∀ k, theta k ≤ U := theta_le h
  have hweighted : Tendsto (fun n => theta (n+1)/2*‖z (n+2)-z (n+1)‖^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (div_nonneg (hpos (n+1)).2.le (by norm_num))
      (sq_nonneg _))
      (fun n => mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hU (n+1))
        (by norm_num)) (sq_nonneg _))
    convert (((hd.comp (tendsto_add_atTop_nat 1)).norm.pow 2).const_mul (U/2)) using 1 <;>
      simp [Nat.add_assoc]
  have hbsub : Tendsto (fun i => zbar (κ i+2)) atTop (𝓝 xs) := by
    convert hz.sub (hr.comp hκ2) using 1 <;> simp
  have hEsub : Tendsto (fun i => energy ϕ z zbar theta xs (κ i)) atTop (𝓝 0) := by
    have hh := (((hbsub.sub_const xs).norm.pow 2).const_mul (ϕ/(ϕ-1))).add
      (hweighted.comp hκ.tendsto_atTop)
    simpa only [sub_self,norm_zero,zero_pow (by norm_num : 2 ≠ 0),mul_zero,zero_add,energy,
      Function.comp_def] using hh
  obtain ⟨he0,he⟩ := energy_facts hcv hF h xs hx
  have hanti := energy_anti hcv hF h xs hx
  have hElim := tendsto_atTop_ciInf hanti
    (show BddBelow (Set.range (energy ϕ z zbar theta xs)) from
    ⟨0,by rintro _ ⟨n,rfl⟩; exact he0 n⟩)
  have hE0 : Tendsto (energy ϕ z zbar theta xs) atTop (𝓝 0) := by
    have hh := tendsto_nhds_unique (hElim.comp hκ.tendsto_atTop) hEsub
    rwa [hh] at hElim
  have hA : 0 < ϕ/(ϕ-1) := div_pos (by linarith [h.one_lt_phi]) (by linarith [h.one_lt_phi])
  have hsq : Tendsto (fun n => ‖zbar (n+2)-xs‖^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sq_nonneg _) (fun n => ?_)
      (show Tendsto (fun n => energy ϕ z zbar theta xs n/(ϕ/(ϕ-1))) atTop (𝓝 0) by
        simpa using hE0.div_const (ϕ/(ϕ-1)))
    apply (le_div_iff₀ hA).mpr
    have hh := mul_nonneg (div_nonneg (hpos (n+1)).2.le (by norm_num : (0:ℝ)≤2))
      (sq_nonneg ‖z (n+2)-z (n+1)‖)
    dsimp [energy]; nlinarith
  have hn : Tendsto (fun n => ‖zbar (n+2)-xs‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt
  have hbar : Tendsto zbar atTop (𝓝 xs) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr ((tendsto_add_atTop_iff_nat 2).mp hn)
  refine ⟨xs,hx,?_,hbar⟩
  simpa using hr.add hbar

end

end GoldenRatioVI.GRLibPort


open Filter Topology GoldenRatioVI GoldenRatioVI.GRLibPort in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Set E} {g : E → ℝ} {F : E → E} {phi lam0 lbar : ℝ}
    {z zbar : ℕ → E} {lam theta : ℕ → ℝ}
    (hg : IsProperConvexLsc D g) (hF : IsMonotoneOn D F) (hS : ∃ zs, IsVISolution D g F zs)
    (hphi : 1 < phi) (hphiG : phi ≤ Real.goldenRatio) (hlam0 : 0 < lam0) (hlbar : 0 < lbar)
    (hrun : IsEGRAALRun D g F phi lam0 lbar z zbar lam theta) :
    Bornology.IsBounded (Set.range zbar) ∧ Bornology.IsBounded (Set.range z) ∧
      Tendsto (fun k => theta k * ‖z k - zbar k‖) atTop (𝓝 0) := by
  obtain ⟨u, hu⟩ := hS
  have h := toRunP hphi hphiG hlam0 hlbar hrun
  obtain ⟨h1, h2⟩ := run_bounded hg.2.1 hF h u hu
  exact ⟨h1, h2, theta_resid hg.2.1 hF h u hu⟩
