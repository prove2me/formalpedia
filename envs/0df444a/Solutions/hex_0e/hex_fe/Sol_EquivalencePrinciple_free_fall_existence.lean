-- Prove2me | solution 1 for EquivalencePrinciple.free_fall_existence
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:13:10.411558+00:00
-- url     : https://prove2.me/submissions/b105410a-ffae-4b76-8baa-8415dcc76d1b

import Definitions.hex_ed.hex_6e.Def_EquivalencePrinciple
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open EquivalencePrinciple
open scoped Topology

private theorem curve_smooth_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (hF : ContDiff ℝ 1 F) (α : ℝ → E) (s : Set ℝ)
    (hs : IsOpen s) (hα : ∀ t ∈ s, HasDerivAt α (F (α t)) t) :
    ContDiffOn ℝ 2 α s := by
  have hd : DifferentiableOn ℝ α s :=
    fun t ht => (hα t ht).differentiableAt.differentiableWithinAt
  have heq : ∀ t ∈ s, deriv α t = F (α t) := fun t ht => (hα t ht).deriv
  have hc0 : ContDiffOn ℝ 0 (deriv α) s := by
    apply contDiffOn_zero.2
    exact (hF.continuous.comp_continuousOn hd.continuousOn).congr heq
  have hc1 : ContDiffOn ℝ 1 α s :=
    (contDiffOn_succ_iff_deriv_of_isOpen hs).2 ⟨hd, by norm_num, hc0⟩
  exact (contDiffOn_succ_iff_deriv_of_isOpen hs).2
    ⟨hd, by norm_num, (hF.comp_contDiffOn hc1).congr heq⟩

theorem solution (G : Vec3 → Vec3) (hG : IsGravField G)
    (t₀ : ℝ) (x₀ v₀ : Vec3) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ x : ℝ → Vec3, ContDiff ℝ 2 x ∧
      x t₀ = x₀ ∧ deriv x t₀ = v₀ ∧
      (∀ t : ℝ, |t - t₀| < δ → deriv (deriv x) t = G (x t)) := by
  let F : (Vec3 × Vec3) → (Vec3 × Vec3) := fun z => (z.2, G z.1)
  have hF : ContDiff ℝ 1 F :=
    contDiff_snd.prodMk ((show ContDiff ℝ 1 G from hG).comp contDiff_fst)
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    (hF.contDiffAt (x := (x₀, v₀))).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  let s : Set ℝ := Set.Ioo (t₀ - ε) (t₀ + ε)
  have hs : IsOpen s := isOpen_Ioo
  have hαC : ContDiffOn ℝ 2 α s := curve_smooth_two F hF α s hs hα
  let b : ContDiffBump t₀ := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  let q : ℝ → Vec3 := fun t => (α t).1
  let v : ℝ → Vec3 := fun t => (α t).2
  let x : ℝ → Vec3 := fun t => b t • q t
  have hqC : ContDiffOn ℝ 2 q s := contDiff_fst.comp_contDiffOn hαC
  have hxC : ContDiff ℝ 2 x := by
    apply contDiff_iff_contDiffAt.2
    intro t
    by_cases ht : t ∈ s
    · exact b.contDiffAt.smul (hqC.contDiffAt (hs.mem_nhds ht))
    · have hdist : ε / 2 < dist t t₀ := by
        rw [Real.dist_eq]
        have hn : ε ≤ |t - t₀| := by
          by_contra hh
          have hlt : |t - t₀| < ε := lt_of_not_ge hh
          have habs := abs_lt.mp hlt
          exact ht ⟨by linarith [habs.1], by linarith [habs.2]⟩
        linarith
      have hev : ∀ᶠ u in 𝓝 t, ε / 2 < dist u t₀ :=
        (continuous_id.dist continuous_const).continuousAt (Ioi_mem_nhds hdist)
      apply (contDiffAt_const (c := (0 : Vec3))).congr_of_eventuallyEq
      filter_upwards [hev] with u hu
      change b u • q u = 0
      rw [b.zero_of_le_dist (by exact hu.le), zero_smul]
  have hnear : ∀ t, |t - t₀| < ε / 4 → x =ᶠ[𝓝 t] q := by
    intro t ht
    have hb : b =ᶠ[𝓝 t] (1 : ℝ → ℝ) :=
      b.eventuallyEq_one_of_mem_ball (by simpa only [Metric.mem_ball, Real.dist_eq] using ht)
    filter_upwards [hb] with u hu
    change b u • q u = q u
    rw [hu, Pi.one_apply, one_smul]
  have hq : ∀ t ∈ s, HasDerivAt q (v t) t := by
    intro t ht
    exact (hα t ht).fst
  have hv : ∀ t ∈ s, HasDerivAt v (G (q t)) t := by
    intro t ht
    exact (hα t ht).snd
  have ht₀ : t₀ ∈ s := ⟨by linarith, by linarith⟩
  have hn₀ := hnear t₀ (by simpa using (show 0 < ε / 4 by linarith))
  refine ⟨ε / 4, by linarith, x, hxC, ?_, ?_, ?_⟩
  · exact hn₀.eq_of_nhds.trans (congrArg Prod.fst hα0)
  · exact hn₀.deriv_eq.trans ((hq t₀ ht₀).deriv.trans (congrArg Prod.snd hα0))
  · intro t ht
    have hn := hnear t ht
    have hts : t ∈ s := by
      have habs := abs_lt.mp ht
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    have hqv : deriv q =ᶠ[𝓝 t] v := by
      filter_upwards [hs.mem_nhds hts] with u hu
      exact (hq u hu).deriv
    calc
      deriv (deriv x) t = deriv (deriv q) t := hn.deriv.deriv_eq
      _ = deriv v t := hqv.deriv_eq
      _ = G (q t) := (hv t hts).deriv
      _ = G (x t) := congrArg G hn.eq_of_nhds.symm
