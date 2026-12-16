-- Prove2me | solution 1 for WhitneyEmbedding.exists_properly_projectable_immersion
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:25:05.117597+00:00
-- url     : https://prove2.me/submissions/2279cc43-978d-44f7-8ee1-48c78144f335

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

/-- Coordinate data for the paraboloid lift `ℝ^K → ℝ^(K+1)`: an inclusion `ι` of the first
`K` coordinates, the projection `P` onto them, and the last basis vector `w`. -/
private lemma lift_data (K : ℕ) :
    ∃ (ι : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin (K + 1)))
      (P : EuclideanSpace ℝ (Fin (K + 1)) →L[ℝ] EuclideanSpace ℝ (Fin K))
      (w : EuclideanSpace ℝ (Fin (K + 1))),
      (∀ y, P (ι y) = y) ∧ P w = 0 ∧ w ≠ 0 := by
  classical
  let Pl : EuclideanSpace ℝ (Fin (K + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin K) :=
    (WithLp.linearEquiv 2 ℝ (Fin K → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi (fun i : Fin K =>
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)).toLinearMap)
  let ιl : EuclideanSpace ℝ (Fin K) →ₗ[ℝ] EuclideanSpace ℝ (Fin (K + 1)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (K + 1) → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi (fun i : Fin (K + 1) =>
        if h : (i : ℕ) < K then (EuclideanSpace.proj (𝕜 := ℝ) (⟨i, h⟩ : Fin K)).toLinearMap
        else 0)
  refine ⟨LinearMap.toContinuousLinearMap ιl, LinearMap.toContinuousLinearMap Pl,
    EuclideanSpace.single (Fin.last K) 1, ?_, ?_, ?_⟩
  · intro y
    ext i
    simp [Pl, ιl, i.isLt]
  · ext i
    simp [Pl, (Fin.castSucc_lt_last i).ne]
  · intro h
    have := congrArg (fun z : EuclideanSpace ℝ (Fin (K + 1)) => z (Fin.last K)) h
    simp at this

theorem solution (n : ℕ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (e : M → EuclideanSpace ℝ (Fin (2 * n + 1)))
    (he : ContMDiff (𝓡 n) (𝓡 (2 * n + 1)) ∞ e) (hei : IsClosedEmbedding e)
    (hed : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (2 * n + 1)) e x)) :
    ∃ (N : ℕ) (G : M → EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin N)),
      ContMDiff (𝓡 n) (𝓡 N) ∞ G ∧ Injective G ∧
      (∀ x, Injective (mfderiv (𝓡 n) (𝓡 N) G x)) ∧ v ≠ 0 ∧
      ∀ (k : ℕ) (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)),
        L v ≠ 0 → IsProperMap (L ∘ G) := by
  obtain ⟨ι, P, w, hPι, hPw, hw⟩ := lift_data (2 * n + 1)
  -- the paraboloid lift `J y = (y, ‖y‖²)`
  set J : EuclideanSpace ℝ (Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin (2 * n + 1 + 1)) :=
    fun y => ι y + (‖y‖ ^ 2) • w with hJdef
  have hJ : ContDiff ℝ ∞ J := ι.contDiff.add ((contDiff_norm_sq ℝ).smul contDiff_const)
  have hPJ : ∀ y, P (J y) = y := fun y => by simp [hJdef, hPι, hPw]
  set G : M → EuclideanSpace ℝ (Fin (2 * n + 1 + 1)) := J ∘ e with hGdef
  have hG : ContMDiff (𝓡 n) (𝓡 (2 * n + 1 + 1)) ∞ G := hJ.contMDiff.comp he
  have hPG : (P ∘ G) = e := funext fun x => hPJ (e x)
  refine ⟨2 * n + 1 + 1, G, w, hG, ?_, ?_, hw, ?_⟩
  · -- injectivity: `P ∘ G = e` is injective
    intro x y hxy
    apply hei.injective
    rw [← hPG]
    simp [hxy]
  · -- immersion: `mfderiv e = mfderiv P ∘ mfderiv G`
    intro x a b hab
    apply hed x
    have hcomp := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 (2 * n + 1 + 1)) (I'' := 𝓡 (2 * n + 1))
      (g := P) x ((P.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
      (hG.mdifferentiableAt (by simp))
    have key : ∀ c, mfderiv (𝓡 n) (𝓡 (2 * n + 1)) (⇑P ∘ G) x c =
        mfderiv (𝓡 (2 * n + 1 + 1)) (𝓡 (2 * n + 1)) (⇑P) (G x)
          (mfderiv (𝓡 n) (𝓡 (2 * n + 1 + 1)) G x c) := fun c => by rw [hcomp]; rfl
    have h' : mfderiv (𝓡 n) (𝓡 (2 * n + 1)) (⇑P ∘ G) x a =
        mfderiv (𝓡 n) (𝓡 (2 * n + 1)) (⇑P ∘ G) x b := by rw [key, key, hab]
    rwa [hPG] at h'
  · -- properness of `L ∘ G` whenever `L w ≠ 0`
    intro k L hLw
    have hcont : Continuous (L ∘ G) := L.continuous.comp hG.continuous
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hcont, fun K hK => ?_⟩
    obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
    set R := max R0 0
    set a := ‖L w‖
    set b := ‖L.comp ι‖
    have ha : 0 < a := norm_pos_iff.mpr hLw
    have hb : 0 ≤ b := norm_nonneg _
    set r := max 1 ((R + b) / a)
    refine (hei.isProperMap.isCompact_preimage (isCompact_closedBall (0 : _) r)).of_isClosed_subset
      (hK.isClosed.preimage hcont) ?_
    intro x hx
    have hxK : ‖L (G x)‖ ≤ R := by
      have := hR0 hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    set t := ‖e x‖
    have ht : 0 ≤ t := norm_nonneg _
    have hLG : L (G x) = (L.comp ι) (e x) + (t ^ 2) • L w := by
      simp [hGdef, hJdef, t, map_add, map_smul]
    have key : a * t ^ 2 ≤ R + b * t := by
      have h1 : ‖(t ^ 2) • L w‖ ≤ ‖L (G x)‖ + ‖(L.comp ι) (e x)‖ := by
        have : (t ^ 2) • L w = L (G x) - (L.comp ι) (e x) := by rw [hLG]; abel
        rw [this]; exact norm_sub_le _ _
      have h2 : ‖(L.comp ι) (e x)‖ ≤ b * t := (L.comp ι).le_opNorm _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      nlinarith
    by_contra hcon
    push Not at hcon
    have h1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) hcon
    have h2 : (R + b) / a < t := lt_of_le_of_lt (le_max_right _ _) hcon
    have h3 : R + b < a * t := by rwa [div_lt_iff₀ ha, mul_comm] at h2
    have hR : 0 ≤ R := le_max_right _ _
    nlinarith
