-- Prove2me | solution 1 for FiniteEnergyPlane.exists_pos_eq_of_image_slice_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T12:39:01.388009+00:00
-- url     : https://prove2.me/submissions/7b245839-9c54-4581-b2a3-f2e8abdf1612

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.LinearAlgebra.Complex.FiniteDimensional



namespace FiniteEnergyPlane

open Metric Filter Topology

theorem exists_pos_eq_of_image_slice_eq_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (Φ : ℝ × ℂ → E)
    (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1))
    (hΦd : ∀ p ∈ Set.Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1,
      Function.Injective (fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) p))
    (hinj : Set.InjOn (fun z => Φ (0, z)) (closedBall 0 1)) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∀ τ ∈ Set.Ioo (-δ) δ, ∀ τ' ∈ Set.Ioo (-δ) δ,
      (fun z => Φ (τ, z)) '' closedBall 0 1 = (fun z => Φ (τ', z)) '' closedBall 0 1 → τ = τ' := by
  set S := Set.Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1 with hS
  have hU : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 one_pos)⟩
  have hUS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ioo (-ε) ε).prod hU
  have hconv : Convex ℝ S := (convex_Ioo _ _).prod (convex_closedBall _ _)
  have hcont : ContinuousOn Φ S := hΦ.continuousOn
  have hcd : ContinuousOn (fderivWithin ℝ Φ S) S := hΦ.continuousOn_fderivWithin hUS le_rfl
  have hdiff : ∀ x ∈ S, HasFDerivWithinAt Φ (fderivWithin ℝ Φ S x) S x := fun x hx =>
    ((hΦ.differentiableOn one_ne_zero) x hx).hasFDerivWithinAt
  -- local injectivity at each point of `S`
  have hloc : ∀ x ∈ S, ∃ r > 0, Set.InjOn Φ (ball x r ∩ S) := by
    intro x hx
    set A := fderivWithin ℝ Φ S x with hA_def
    obtain ⟨K, hK, hAK⟩ :=
      (LinearMap.injective_iff_antilipschitz (A : ℝ × ℂ →ₗ[ℝ] E)).1 (hΦd x hx)
    have hlow : ∀ h : ℝ × ℂ, ‖h‖ ≤ K * ‖A h‖ := by
      intro h
      have := hAK.le_mul_dist h 0
      simpa [dist_eq_norm] using this
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    set c := (K : ℝ)⁻¹ / 2 with hc_def
    have hc : 0 < c := by positivity
    obtain ⟨r, hr, hrx⟩ := Metric.continuousOn_iff.1 hcd x hx c hc
    refine ⟨r, hr, fun p hp q hq hpq => ?_⟩
    have mv := ((convex_ball x r).inter hconv).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := Φ) (f' := fun y => fderivWithin ℝ Φ S y) (φ := A) (C := c)
      (fun y hy => (hdiff y hy.2).mono Set.inter_subset_right)
      (fun y hy => by
        have := hrx y hy.2 (mem_ball.1 hy.1)
        rw [dist_eq_norm] at this
        exact this.le) hq hp
    rw [hpq, sub_self, zero_sub, norm_neg] at mv
    have h1 := hlow (p - q)
    have h2 : K * ‖A (p - q)‖ ≤ K * (c * ‖p - q‖) := by gcongr
    have h3 : (K : ℝ) * (c * ‖p - q‖) = ‖p - q‖ / 2 := by
      rw [hc_def]; field_simp
    have h4 : ‖p - q‖ ≤ 0 := by linarith [norm_nonneg (p - q)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)
  -- compactness
  by_contra hcon
  push_neg at hcon
  have hδn : ∀ n : ℕ, 0 < ε / 2 * (1 / ((n : ℝ) + 1)) := fun n => by positivity
  have hδle : ∀ n : ℕ, ε / 2 * (1 / ((n : ℝ) + 1)) ≤ ε / 2 := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hbad : ∀ n : ℕ, ∃ τ τ' : ℝ, ∃ z' : ℂ, |τ| < ε / 2 * (1 / ((n : ℝ) + 1)) ∧
      |τ'| < ε / 2 * (1 / ((n : ℝ) + 1)) ∧ z' ∈ closedBall (0 : ℂ) 1 ∧ τ ≠ τ' ∧
      Φ (τ', z') = Φ (τ, 0) := by
    intro n
    obtain ⟨τ, hτ, τ', hτ', himg, hne⟩ := hcon _ (hδn n) (by linarith [hδle n])
    have h0 : Φ (τ, 0) ∈ (fun z => Φ (τ', z)) '' closedBall 0 1 := by
      rw [← himg]; exact ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    obtain ⟨z', hz', hz'eq⟩ := h0
    exact ⟨τ, τ', z', abs_lt.2 hτ, abs_lt.2 hτ', hz', hne, hz'eq⟩
  choose τ τ' z' hτ hτ' hz' hne heq using hbad
  set K' := Set.Icc (-(ε / 2)) (ε / 2) ×ˢ closedBall (0 : ℂ) 1 with hK'
  have hK'c : IsCompact (K' ×ˢ K') :=
    (isCompact_Icc.prod (isCompact_closedBall 0 1)).prod (isCompact_Icc.prod (isCompact_closedBall 0 1))
  have hK'S : K' ⊆ S := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hw⟩
  have hmem : ∀ n, ((τ n, (0 : ℂ)), (τ' n, z' n)) ∈ K' ×ˢ K' := by
    intro n
    have a1 := abs_lt.1 ((hτ n).trans_le (hδle n))
    have a2 := abs_lt.1 ((hτ' n).trans_le (hδle n))
    exact ⟨⟨⟨a1.1.le, a1.2.le⟩, mem_closedBall_self zero_le_one⟩, ⟨⟨a2.1.le, a2.2.le⟩, hz' n⟩⟩
  obtain ⟨⟨a, b⟩, hab, φ, hφ, hlim⟩ := hK'c.tendsto_subseq hmem
  have hδlim : Tendsto (fun n : ℕ => ε / 2 * (1 / ((φ n : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul (ε / 2)
    simpa using this
  have hpa : Tendsto (fun n => (τ (φ n), (0 : ℂ))) atTop (𝓝 a) :=
    (continuous_fst.tendsto _).comp hlim
  have hqb : Tendsto (fun n => (τ' (φ n), z' (φ n))) atTop (𝓝 b) :=
    (continuous_snd.tendsto _).comp hlim
  have ha1 : a.1 = 0 := by
    have hl : Tendsto (fun n => |τ (φ n)|) atTop (𝓝 |a.1|) :=
      ((continuous_abs.comp continuous_fst).tendsto _).comp hpa
    have : |a.1| ≤ 0 := le_of_tendsto_of_tendsto' hl hδlim (fun n => (hτ (φ n)).le)
    exact abs_nonpos_iff.1 this
  have hb1 : b.1 = 0 := by
    have hl : Tendsto (fun n => |τ' (φ n)|) atTop (𝓝 |b.1|) :=
      ((continuous_abs.comp continuous_fst).tendsto _).comp hqb
    have : |b.1| ≤ 0 := le_of_tendsto_of_tendsto' hl hδlim (fun n => (hτ' (φ n)).le)
    exact abs_nonpos_iff.1 this
  have haS : a ∈ S := hK'S hab.1
  have hbS : b ∈ S := hK'S hab.2
  have hpS : ∀ n, (τ (φ n), (0 : ℂ)) ∈ S := fun n => hK'S (hmem (φ n)).1
  have hqS : ∀ n, (τ' (φ n), z' (φ n)) ∈ S := fun n => hK'S (hmem (φ n)).2
  have hΦa : Tendsto (fun n => Φ (τ (φ n), 0)) atTop (𝓝 (Φ a)) :=
    (hcont a haS).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hpa, Eventually.of_forall hpS⟩)
  have hΦb : Tendsto (fun n => Φ (τ' (φ n), z' (φ n))) atTop (𝓝 (Φ b)) :=
    (hcont b hbS).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hqb, Eventually.of_forall hqS⟩)
  have hΦab : Φ a = Φ b := by
    refine tendsto_nhds_unique hΦa ?_
    simpa only [heq] using hΦb
  have hab' : a = b := by
    have ha2 : a.2 ∈ closedBall (0 : ℂ) 1 := haS.2
    have hb2 : b.2 ∈ closedBall (0 : ℂ) 1 := hbS.2
    have e1 : a = (0, a.2) := Prod.ext ha1 rfl
    have e2 : b = (0, b.2) := Prod.ext hb1 rfl
    have : a.2 = b.2 := hinj ha2 hb2 (by
      show Φ (0, a.2) = Φ (0, b.2)
      rw [← e1, ← e2]; exact hΦab)
    exact Prod.ext (ha1.trans hb1.symm) this
  subst hab'
  obtain ⟨r, hr, hrinj⟩ := hloc a haS
  have ev1 : ∀ᶠ n in atTop, (τ (φ n), (0 : ℂ)) ∈ ball a r := hpa (ball_mem_nhds a hr)
  have ev2 : ∀ᶠ n in atTop, (τ' (φ n), z' (φ n)) ∈ ball a r := hqb (ball_mem_nhds a hr)
  obtain ⟨n, hn1, hn2⟩ := (ev1.and ev2).exists
  have := hrinj ⟨hn1, hpS n⟩ ⟨hn2, hqS n⟩ (heq (φ n)).symm
  exact hne (φ n) (congrArg Prod.fst this)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (Φ : ℝ × ℂ → E)
    (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1))
    (hΦd : ∀ p ∈ Set.Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1,
      Function.Injective (fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) p))
    (hinj : Set.InjOn (fun z => Φ (0, z)) (closedBall 0 1)) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∀ τ ∈ Set.Ioo (-δ) δ, ∀ τ' ∈ Set.Ioo (-δ) δ,
      (fun z => Φ (τ, z)) '' closedBall 0 1 = (fun z => Φ (τ', z)) '' closedBall 0 1 → τ = τ' :=
  exists_pos_eq_of_image_slice_eq_aux ε hε Φ hΦ hΦd hinj
