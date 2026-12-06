-- Prove2me | solution 1 for FiniteEnergyPlane.exists_subseq_tendsto_eLpNorm_linearization_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T21:25:51.222427+00:00
-- url     : https://prove2.me/submissions/288d79b2-8091-4d92-b882-51faf6101c45

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.hex_68.hex_e4.Thm_FiniteEnergyPlane_fderivWithin_ccwLoop_mem_range_fderiv
import Theorems.hex_b7.hex_f1.Thm_FiniteEnergyPlane_exists_normalFrame_of_isEmbeddedHoloDisk
import Theorems.hex_0a.hex_40.Thm_FiniteEnergyPlane_disk_riemannHilbert_exists_subseq_tendsto
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_72.hex_58.Thm_FiniteEnergyPlane_hasLoopWind_mul
import Theorems.hex_89.hex_a9.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_pow
import Theorems.hex_e0.hex_7a.Thm_FiniteEnergyPlane_deriv_dbarJ_add_smul_frame
import Theorems.hex_66.hex_c9.Thm_FiniteEnergyPlane_exists_real_smul_of_add_mem_range



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem krc_eLpNorm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (p : ℝ≥0∞) (C : ℝ≥0) (f : ℂ → E) (g : ℂ → F)
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C * ‖g z‖) :
    eLpNorm f p (volume.restrict (ball 0 1)) ≤ C * eLpNorm g p (volume.restrict (ball 0 1)) := by
  have h' := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (ae_restrict_of_forall_mem (μ := volume) measurableSet_ball h) p
  simpa using h'

theorem krc_bound {E : Type*} [NormedAddCommGroup E] (T : ℂ → E)
    (hT : ContinuousOn T (closedBall 0 1)) : ∃ C : ℝ≥0, ∀ z ∈ closedBall (0 : ℂ) 1, ‖T z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hT
  exact ⟨C.toNNReal, fun z hz => (hC z hz).trans (Real.le_coe_toNNReal C)⟩

theorem krc_eLpNorm_add_le {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    (p : ℝ≥0∞) (hp : 1 ≤ p) (f₁ f₂ : ℂ → E)
    (h₁ : ContinuousOn f₁ (ball 0 1)) (h₂ : ContinuousOn f₂ (ball 0 1)) :
    eLpNorm (fun z => f₁ z + f₂ z) p (volume.restrict (ball 0 1)) ≤
      eLpNorm f₁ p (volume.restrict (ball 0 1)) + eLpNorm f₂ p (volume.restrict (ball 0 1)) :=
  eLpNorm_add_le (h₁.aestronglyMeasurable measurableSet_ball)
    (h₂.aestronglyMeasurable measurableSet_ball) hp

theorem krc_eLpNorm_congr {E : Type*} [NormedAddCommGroup E] (p : ℝ≥0∞) (f g : ℂ → E)
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) :
    eLpNorm f p (volume.restrict (ball 0 1)) = eLpNorm g p (volume.restrict (ball 0 1)) :=
  eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_ball h)


end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem krc_hasLoopWind_const (c : ℂ) (hc : c ≠ 0) : HasLoopWind (fun _ => c) ((0 : ℕ) : ℤ) := by
  refine ⟨continuous_const, fun _ => rfl, fun _ => hc, fun _ => Complex.arg c, continuous_const,
    fun _ => ?_, by simp⟩
  exact (Complex.norm_mul_exp_arg_mul_I c).symm

theorem krc_uniqueDiffOn : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1) (by
    rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)

theorem krc_norm_ccwLoop (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  unfold ccwLoop
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp

theorem krc_ccwLoop_mem (t : ℝ) : ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, krc_norm_ccwLoop]

theorem krc_ccwLoop_ne (t : ℝ) : ccwLoop 1 t ≠ 0 := by
  intro h; have := krc_norm_ccwLoop t; rw [h, norm_zero] at this; exact zero_ne_one this

theorem krc_tendsto_mul {f : ℕ → ℝ≥0∞} (C : ℝ≥0) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => (C : ℝ≥0∞) * f n) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul hf (Or.inr ENNReal.coe_ne_top) (a := (C : ℝ≥0∞))
  simpa using h

theorem krc_tendsto_add {f g : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0))
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto (fun n => f n + g n) atTop (𝓝 0) := by
  simpa using hf.add hg

theorem exists_subseq_tendsto_eLpNorm_linearization_kernel_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤)
    (ξ g : ℕ → ℂ → V 1) (B : ℝ≥0)
    (hξ : ∀ n, ContDiffOn ℝ ∞ (ξ n) (closedBall 0 1))
    (hξb : ∀ n t, ξ n (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)))
    (hξB : ∀ n, eLpNorm (ξ n) p (volume.restrict (ball 0 1)) ≤ B)
    (hL : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ n) z) 0 = g n z)
    (hg0 : Tendsto (fun n => eLpNorm (g n) p (volume.restrict (ball 0 1))) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) ∧
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • κ) z) 0 = 0) ∧
      Tendsto (fun n => eLpNorm (ξ (φ n) - κ) p (volume.restrict (ball 0 1))) atTop (𝓝 0) := by
  classical
  set D : Set ℂ := closedBall 0 1 with hD
  set J := Jtilde H J₀ with hJdef
  set μ : Measure ℂ := volume.restrict (ball (0 : ℂ) 1) with hμ
  have hp1 : (1 : ℝ≥0∞) ≤ p := one_le_two.trans hp.le
  have hpeq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp'.ne
  have hpr : (2 : ℝ) < p.toReal := by
    have h := ENNReal.toReal_strict_mono hp'.ne hp
    simpa using h
  obtain ⟨N, hN, hNJ, hNinj, hNb⟩ :=
    exists_normalFrame_of_isEmbeddedHoloDisk H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀
  have hu₀' := hu₀
  obtain ⟨⟨-, hu, hu0, -, -, -⟩, -⟩ := hu₀'
  simp only [Finset.coe_empty, Set.diff_empty] at hu hu0
  have hDU : UniqueDiffOn ℝ D := krc_uniqueDiffOn
  have hBD : ball (0 : ℂ) 1 ⊆ D := ball_subset_closedBall
  have hnD : ∀ w ∈ ball (0 : ℂ) 1, D ∈ 𝓝 w := fun w hw =>
    mem_of_superset (isOpen_ball.mem_nhds hw) hBD
  obtain ⟨hOo, hJc, -⟩ := (jtilde_isAlmostComplexOn H hH J₀ hJ₀).1
  have huO : Set.MapsTo u₀ D {y : V 1 | y ≠ 0} := fun z hz => hu0 z hz
  -- the frame `Ψ z (a, b) = Du₀(z) a + N z b`
  set Du : ℂ → ℂ →L[ℝ] V 1 := fun z => fderivWithin ℝ u₀ D z with hDudef
  have hDus : ContDiffOn ℝ ∞ Du D := hu.fderivWithin hDU (by simp)
  set Ψ : ℂ → ℂ × ℂ →L[ℝ] V 1 := fun z =>
    (Du z).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) + (N z).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
    with hΨdef
  have hΨapp : ∀ z p, Ψ z p = Du z p.1 + N z p.2 := fun z p => rfl
  have hΨs : ContDiffOn ℝ ∞ Ψ D :=
    (hDus.clm_comp contDiffOn_const).add (hN.clm_comp contDiffOn_const)
  have hΨbij : ∀ z ∈ D, Function.Bijective (Ψ z) := by
    intro z hz
    have hinj : Function.Injective (Ψ z) := by
      intro p q hpq
      rw [hΨapp, hΨapp] at hpq
      have h0 : Du z (p.1 - q.1) + N z (p.2 - q.2) = 0 := by
        rw [map_sub, map_sub, ← sub_eq_zero.mpr hpq]; abel
      obtain ⟨h1, h2⟩ := hNinj z hz _ _ h0
      exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
    refine ⟨hinj, ?_⟩
    have hrank : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (V 1) := by
      simp [Module.finrank_prod, Complex.finrank_real_complex]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
      (f := (Ψ z : ℂ × ℂ →ₗ[ℝ] V 1))).mp hinj
  have hEq : ∀ z ∈ D, ∃ E : (ℂ × ℂ) ≃L[ℝ] V 1, (E : ℂ × ℂ →L[ℝ] V 1) = Ψ z := by
    intro z hz
    exact ⟨(LinearEquiv.ofBijective (Ψ z : ℂ × ℂ →ₗ[ℝ] V 1) (hΨbij z hz)).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun x => rfl⟩
  have hΨinvs : ContDiffOn ℝ ∞ (fun z => (Ψ z).inverse) D := by
    intro z hz
    obtain ⟨E, hE⟩ := hEq z hz
    have h := contDiffAt_map_inverse (n := ∞) E
    rw [hE] at h
    exact h.comp_contDiffWithinAt z (hΨs z hz)
  have hΨright : ∀ z ∈ D, ∀ y, Ψ z ((Ψ z).inverse y) = y := by
    intro z hz y
    obtain ⟨E, hE⟩ := hEq z hz
    rw [← hE, ContinuousLinearMap.inverse_equiv]
    simp
  have hΨleft : ∀ z ∈ D, ∀ v, (Ψ z).inverse (Ψ z v) = v := by
    intro z hz v
    obtain ⟨E, hE⟩ := hEq z hz
    rw [← hE, ContinuousLinearMap.inverse_equiv]
    simp
  -- the zeroth-order term on the normal part
  set dN : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] V 1 := fun z => fderivWithin ℝ N D z with hdNdef
  have hdNs : ContDiffOn ℝ ∞ dN D := hN.fderivWithin hDU (by simp)
  set Kw : ℂ → ℂ →L[ℝ] V 1 := fun z => dN z 1 + (J (u₀ z)).comp (dN z Complex.I) +
      ((fderiv ℝ J (u₀ z)).flip (Du z Complex.I)).comp (N z) with hKwdef
  have hJu : ContDiffOn ℝ ∞ (fun z => J (u₀ z)) D := hJc.comp hu huO
  have hdJ : ContDiffOn ℝ ∞ (fderiv ℝ J) {y : V 1 | y ≠ 0} := hJc.fderiv_of_isOpen hOo (by simp)
  have hdJu : ContDiffOn ℝ ∞ (fun z => fderiv ℝ J (u₀ z)) D := hdJ.comp hu huO
  have hKs : ContDiffOn ℝ ∞ Kw D := by
    have h1 : ContDiffOn ℝ ∞ (fun z => dN z 1) D := hdNs.clm_apply contDiffOn_const
    have h2 : ContDiffOn ℝ ∞ (fun z => dN z Complex.I) D := hdNs.clm_apply contDiffOn_const
    have h3 : ContDiffOn ℝ ∞ (fun z => Du z Complex.I) D := hDus.clm_apply contDiffOn_const
    have h4 : ContDiffOn ℝ ∞ (fun z => (fderiv ℝ J (u₀ z)).flip (Du z Complex.I)) D := by
      have := ((ContinuousLinearMap.flipₗᵢ ℝ (V 1) (V 1) (V 1)).contDiff.comp_contDiffOn
        hdJu).clm_apply h3
      simpa using this
    exact (h1.add (hJu.clm_comp h2)).add (h4.clm_comp hN)
  set M : ℂ → ℂ →L[ℝ] ℂ × ℂ := fun z => ((Ψ z).inverse).comp (Kw z) with hMdef
  have hMs : ContDiffOn ℝ ∞ M D := hΨinvs.clm_comp hKs
  set A₁ : ℂ → ℂ →L[ℝ] ℂ := fun z => (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (M z) with hA₁def
  set A₂ : ℂ → ℂ →L[ℝ] ℂ := fun z => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (M z) with hA₂def
  have hA₁s : ContDiffOn ℝ ∞ A₁ D := contDiffOn_const.clm_comp hMs
  have hA₂s : ContDiffOn ℝ ∞ A₂ D := contDiffOn_const.clm_comp hMs
  have hKsplit : ∀ z ∈ D, ∀ x, Kw z x = Du z (A₁ z x) + N z (A₂ z x) := by
    intro z hz x
    rw [← hΨright z hz (Kw z x), hΨapp]; rfl
  -- the frame identity
  have hFI : ∀ a b : ℂ → ℂ, ContDiffOn ℝ ∞ a D → ContDiffOn ℝ ∞ b D → ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • fun w => Du w (a w) + N w (b w)) z) 0 =
        Ψ z (ds a z + Complex.I * dt a z + A₁ z (b z), ds b z + Complex.I * dt b z + A₂ z (b z)) := by
    intro a b has hbs z hz
    have h := deriv_dbarJ_add_smul_frame H hH e z₀ J₀ hJ₀ u₀ hu₀ N hN hNJ a b has hbs z hz
    rw [h, hΨapp]
    have hk := hKsplit z (hBD hz) (b z)
    simp only [hKwdef, hdNdef, hDudef] at hk
    rw [hk]
    simp only [map_add]
    abel
  -- the germ of the variation
  have hgerm : ∀ ξ₁ ξ₂ : ℂ → V 1, ∀ z ∈ ball (0 : ℂ) 1, (∀ w ∈ D, ξ₁ w = ξ₂ w) →
      deriv (fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • ξ₁) z) 0 =
        deriv (fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • ξ₂) z) 0 := by
    intro ξ₁ ξ₂ z hz h12
    congr 1
    funext τ
    have hev : (u₀ + τ • ξ₁) =ᶠ[𝓝 z] (u₀ + τ • ξ₂) := by
      filter_upwards [hnD z hz] with w hw
      simp only [Pi.add_apply, Pi.smul_apply, h12 w hw]
    unfold JHolomorphic.dbarJ
    rw [hev.fderiv_eq, hev.eq_of_nhds]
  -- boundary data
  have hc0c : Continuous c₀ := by
    have : Continuous fun t => (c₀ t - z₀) + z₀ := hc₀.2.1.add continuous_const
    simpa using this
  have hinjDe : ∀ t, Function.Injective (fderiv ℝ e (c₀ t)) := fun t =>
    he.2.2.2.2 (c₀ t) (ball_subset_ball he.2.1.le (hc₀.1 t).1)
  have hDuB : ∀ t, Du (ccwLoop 1 t) (Complex.I * ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)) :=
    fun t => fderivWithin_ccwLoop_mem_range_fderiv e (he.1.of_le (by simp)) c₀ hc0c hinjDe
      u₀ (hu.of_le (by simp)) (fun t => (hc₀.1 t).2) t
  have hbdec : ∀ t, ∀ x y : ℂ, Du (ccwLoop 1 t) x + N (ccwLoop 1 t) y ∈
      Set.range (fderiv ℝ e (c₀ t)) →
      ∃ r s : ℝ, x = r • (Complex.I * ccwLoop 1 t) ∧ y = s • (1 : ℂ) := fun t x y hxy =>
    exists_real_smul_of_add_mem_range (fderiv ℝ e (c₀ t)) (Du (ccwLoop 1 t)) (N (ccwLoop 1 t)) (hinjDe t)
      (ccwLoop 1 t) (krc_ccwLoop_ne t) (hNinj _ (krc_ccwLoop_mem t)) (hDuB t) (hNb t) x y hxy
  -- components of `ξ n`
  set a : ℕ → ℂ → ℂ := fun n z => ((Ψ z).inverse (ξ n z)).1 with hadef
  set b : ℕ → ℂ → ℂ := fun n z => ((Ψ z).inverse (ξ n z)).2 with hbdef
  have has : ∀ n, ContDiffOn ℝ ∞ (a n) D := fun n =>
    contDiff_fst.comp_contDiffOn (hΨinvs.clm_apply (hξ n))
  have hbs : ∀ n, ContDiffOn ℝ ∞ (b n) D := fun n =>
    contDiff_snd.comp_contDiffOn (hΨinvs.clm_apply (hξ n))
  have hξrep : ∀ n, ∀ z ∈ D, ξ n z = Du z (a n z) + N z (b n z) := by
    intro n z hz
    rw [← hΨapp z ((Ψ z).inverse (ξ n z)), hΨright z hz]
  have hab : ∀ n t, (∃ r : ℝ, a n (ccwLoop 1 t) = r • (Complex.I * ccwLoop 1 t)) ∧
      ∃ s : ℝ, b n (ccwLoop 1 t) = s • (1 : ℂ) := by
    intro n t
    have h := hξb n t
    rw [hξrep n _ (krc_ccwLoop_mem t)] at h
    obtain ⟨r, s, hr, hs⟩ := hbdec t _ _ h
    exact ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
  -- `L ξ n` in the frame
  have hLrep : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, g n z = Ψ z (ds (a n) z + Complex.I * dt (a n) z +
      A₁ z (b n z), ds (b n) z + Complex.I * dt (b n) z + A₂ z (b n z)) := by
    intro n z hz
    rw [← hL n z hz, hgerm _ (fun w => Du w (a n w) + N w (b n w)) z hz (hξrep n),
      hFI _ _ (has n) (hbs n) z hz]
  have hres : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, (Ψ z).inverse (g n z) = (ds (a n) z +
      Complex.I * dt (a n) z + A₁ z (b n z), ds (b n) z + Complex.I * dt (b n) z + A₂ z (b n z)) := by
    intro n z hz
    rw [hLrep n z hz, hΨleft z (hBD hz)]
  -- continuity on the open disk
  have hcd : ∀ w : ℂ → ℂ, ContDiffOn ℝ ∞ w D →
      ContinuousOn (fun z => ds w z + Complex.I * dt w z) (ball 0 1) := by
    intro w hw
    have hf : ContinuousOn (fderiv ℝ w) (ball 0 1) :=
      ((hw.mono hBD).continuousOn_fderiv_of_isOpen isOpen_ball (by simp))
    exact (hf.clm_apply continuousOn_const).add
      (continuousOn_const.mul (hf.clm_apply continuousOn_const))
  have hgc : ∀ n, ContinuousOn (g n) (ball 0 1) := by
    intro n
    refine ContinuousOn.congr ?_ (hLrep n)
    refine (hΨs.continuousOn.mono hBD).clm_apply (ContinuousOn.prodMk ?_ ?_)
    · exact (hcd _ (has n)).add ((hA₁s.continuousOn.mono hBD).clm_apply
        ((hbs n).continuousOn.mono hBD))
    · exact (hcd _ (hbs n)).add ((hA₂s.continuousOn.mono hBD).clm_apply
        ((hbs n).continuousOn.mono hBD))
  -- bounds on the closed disk
  obtain ⟨Ci, hCi⟩ := krc_bound _ hΨinvs.continuousOn
  obtain ⟨CΨ, hCΨ⟩ := krc_bound _ hΨs.continuousOn
  obtain ⟨CA, hCA⟩ := krc_bound _ hA₁s.continuousOn
  have hinvle : ∀ z ∈ D, ∀ v, ‖(Ψ z).inverse v‖ ≤ Ci * ‖v‖ := fun z hz v =>
    ((Ψ z).inverse.le_opNorm v).trans (by gcongr; exact hCi z hz)
  have hbL : ∀ n, eLpNorm (b n) p μ ≤ ((Ci * B : ℝ≥0) : ℝ≥0∞) := by
    intro n
    refine (krc_eLpNorm_le p Ci (b n) (ξ n) fun z hz => ?_).trans ?_
    · exact (norm_snd_le _).trans (hinvle z (hBD hz) _)
    · push_cast; gcongr; exact hξB n
  have haL : ∀ n, eLpNorm (a n) p μ ≤ ((Ci * B : ℝ≥0) : ℝ≥0∞) := by
    intro n
    refine (krc_eLpNorm_le p Ci (a n) (ξ n) fun z hz => ?_).trans ?_
    · exact (norm_fst_le _).trans (hinvle z (hBD hz) _)
    · push_cast; gcongr; exact hξB n
  -- the normal part
  have hRb := disk_riemannHilbert_exists_subseq_tendsto A₂ hA₂s (fun _ => (1 : ℂ)) contDiff_const 0
    (by simpa using krc_hasLoopWind_const 1 one_ne_zero) p.toReal hpr (fun _ => 0) contDiffOn_const
    b hbs (fun n t => (hab n t).2) ⟨Ci * B, by rw [hpeq]; exact hbL⟩ (by
      rw [hpeq]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (krc_tendsto_mul Ci hg0)
        (fun _ => bot_le) (fun n => krc_eLpNorm_le p Ci _ (g n) fun z hz => ?_)
      have h := hinvle z (hBD hz) (g n z)
      rw [hres n z hz] at h
      simpa using (norm_snd_le _).trans h)
  obtain ⟨ψ₁, hψ₁, β, hβs, hβeq, hβb, -, hβL⟩ := hRb
  rw [hpeq] at hβL
  -- the tangential part
  have hφ : ContDiff ℝ ∞ (fun t : ℝ => Complex.I * ccwLoop 1 t) := by
    have hre : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
    unfold ccwLoop
    exact contDiff_const.mul (contDiff_const.mul (Complex.contDiff_exp.comp
      (hre.mul contDiff_const)))
  have hwind : HasLoopWind (fun t : ℝ => Complex.I * ccwLoop 1 t) ((1 : ℕ) : ℤ) := by
    have h := hasLoopWind_mul (krc_hasLoopWind_const Complex.I Complex.I_ne_zero)
      (hasLoopWind_ccwLoop_pow 1)
    simpa using h
  have hbβc : ∀ i, ContinuousOn (fun z => -(A₁ z (b (ψ₁ i) z - β z))) (ball 0 1) := fun i =>
    ((hA₁s.continuousOn.mono hBD).clm_apply
      (((hbs _).continuousOn.mono hBD).sub (hβs.continuousOn.mono hBD))).neg
  have hRa := disk_riemannHilbert_exists_subseq_tendsto (fun _ => (0 : ℂ →L[ℝ] ℂ))
    contDiffOn_const (fun t : ℝ => Complex.I * ccwLoop 1 t) hφ _ hwind p.toReal hpr
    (fun ζ => -(A₁ ζ (β ζ))) (hA₁s.clm_apply hβs).neg (fun i => a (ψ₁ i)) (fun i => has _)
    (fun i t => (hab _ t).1) ⟨Ci * B, by rw [hpeq]; exact fun i => haL _⟩ (by
      rw [hpeq]
      have hup : Tendsto (fun i => (Ci : ℝ≥0∞) * eLpNorm (g (ψ₁ i)) p μ +
          (CA : ℝ≥0∞) * eLpNorm (fun z => b (ψ₁ i) z - β z) p μ) atTop (𝓝 0) :=
        krc_tendsto_add (krc_tendsto_mul Ci (hg0.comp hψ₁.tendsto_atTop))
          (krc_tendsto_mul CA hβL)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun _ => bot_le) (fun i => ?_)
      have hcong : eLpNorm (fun ζ => ds (a (ψ₁ i)) ζ + Complex.I * dt (a (ψ₁ i)) ζ +
          (fun _ => (0 : ℂ →L[ℝ] ℂ)) ζ (a (ψ₁ i) ζ) - -(A₁ ζ (β ζ))) p μ =
          eLpNorm (fun z => ((Ψ z).inverse (g (ψ₁ i) z)).1 + -(A₁ z (b (ψ₁ i) z - β z))) p μ := by
        refine krc_eLpNorm_congr p _ _ fun z hz => ?_
        rw [hres _ z hz]
        simp only [ContinuousLinearMap.zero_apply, add_zero, map_sub]
        abel
      rw [hcong]
      have hc1 : ContinuousOn (fun z => ((Ψ z).inverse (g (ψ₁ i) z)).1) (ball 0 1) :=
        continuous_fst.comp_continuousOn
          ((hΨinvs.continuousOn.mono hBD).clm_apply (hgc _))
      refine (krc_eLpNorm_add_le p hp1 _ _ hc1 (hbβc i)).trans (add_le_add ?_ ?_)
      · exact krc_eLpNorm_le p Ci _ _ fun z hz =>
          (norm_fst_le _).trans (hinvle z (hBD hz) _)
      · refine krc_eLpNorm_le p CA _ _ fun z hz => ?_
        rw [norm_neg]
        exact ((A₁ z).le_opNorm _).trans (by gcongr; exact hCA z (hBD hz)))
  obtain ⟨ψ₂, hψ₂, α, hαs, hαeq, hαb, -, hαL⟩ := hRa
  rw [hpeq] at hαL
  -- the limit
  refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, fun z => Du z (α z) + N z (β z),
    (hDus.clm_apply hαs).add (hN.clm_apply hβs), ?_, ?_, ?_⟩
  · intro t
    obtain ⟨r, hr⟩ := hαb t
    obtain ⟨s, hs⟩ := hβb t
    obtain ⟨x, hx⟩ := hDuB t
    obtain ⟨y, hy⟩ := hNb t
    refine ⟨r • x + s • y, ?_⟩
    rw [map_add, map_smul, map_smul, hx, hy]
    show _ = Du (ccwLoop 1 t) (α (ccwLoop 1 t)) + N (ccwLoop 1 t) (β (ccwLoop 1 t))
    rw [hr, hs, map_smul, map_smul]
  · intro z hz
    rw [hFI _ _ hαs hβs z hz]
    have h1 := hαeq z hz
    have h2 := hβeq z hz
    simp only [ContinuousLinearMap.zero_apply, add_zero] at h1
    rw [h1, h2, neg_add_cancel, hΨapp, map_zero, map_zero, add_zero]
  · have hup : Tendsto (fun i => (CΨ : ℝ≥0∞) * (eLpNorm (fun z => a (ψ₁ (ψ₂ i)) z - α z) p μ +
        eLpNorm (fun z => b (ψ₁ (ψ₂ i)) z - β z) p μ)) atTop (𝓝 0) :=
      krc_tendsto_mul CΨ (krc_tendsto_add hαL (hβL.comp hψ₂.tendsto_atTop))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ => bot_le) (fun i => ?_)
    set n := ψ₁ (ψ₂ i)
    have hca : ContinuousOn (fun z => ‖a n z - α z‖) (ball 0 1) :=
      (((has n).continuousOn.mono hBD).sub (hαs.continuousOn.mono hBD)).norm
    have hcb : ContinuousOn (fun z => ‖b n z - β z‖) (ball 0 1) :=
      (((hbs n).continuousOn.mono hBD).sub (hβs.continuousOn.mono hBD)).norm
    refine (krc_eLpNorm_le p CΨ _ (fun z => ‖a n z - α z‖ + ‖b n z - β z‖) fun z hz => ?_).trans ?_
    · have hzD := hBD hz
      have hrep : (ξ ((ψ₁ ∘ ψ₂) i) - fun z => Du z (α z) + N z (β z)) z =
          Ψ z (a n z - α z, b n z - β z) := by
        rw [Pi.sub_apply, show ξ ((ψ₁ ∘ ψ₂) i) z = _ from hξrep n z hzD]
        simp only [hΨapp, map_sub]
        abel
      rw [hrep]
      refine ((Ψ z).le_opNorm _).trans ?_
      have hn : ‖(a n z - α z, b n z - β z)‖ ≤ ‖‖a n z - α z‖ + ‖b n z - β z‖‖ := by
        rw [Real.norm_of_nonneg (by positivity), Prod.norm_def]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _))
      exact mul_le_mul (hCΨ z hzD) hn (norm_nonneg _) (by positivity)
    · gcongr
      refine (krc_eLpNorm_add_le p hp1 _ _ hca hcb).trans (le_of_eq ?_)
      rw [eLpNorm_norm, eLpNorm_norm]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤)
    (ξ g : ℕ → ℂ → V 1) (B : ℝ≥0)
    (hξ : ∀ n, ContDiffOn ℝ ∞ (ξ n) (closedBall 0 1))
    (hξb : ∀ n t, ξ n (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)))
    (hξB : ∀ n, eLpNorm (ξ n) p (volume.restrict (ball 0 1)) ≤ B)
    (hL : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ n) z) 0 = g n z)
    (hg0 : Tendsto (fun n => eLpNorm (g n) p (volume.restrict (ball 0 1))) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) ∧
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • κ) z) 0 = 0) ∧
      Tendsto (fun n => eLpNorm (ξ (φ n) - κ) p (volume.restrict (ball 0 1))) atTop (𝓝 0) :=
  exists_subseq_tendsto_eLpNorm_linearization_kernel_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ p hp hp' ξ g B hξ hξb hξB hL hg0
