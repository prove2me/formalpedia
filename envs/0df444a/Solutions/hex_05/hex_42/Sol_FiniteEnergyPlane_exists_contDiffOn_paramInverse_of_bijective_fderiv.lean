-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiffOn_paramInverse_of_bijective_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-07T18:44:47.936934+00:00
-- url     : https://prove2.me/submissions/e7c14a95-0d0e-45be-aaba-273ddc599080

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib
import Theorems.hex_45.hex_42.Thm_FiniteEnergyPlane_exists_contDiffOn_inverse_of_injOn_of_bijective_fderiv



namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem chipp_norm_diag {E : Type*} [NormedAddCommGroup E] (a : E) : ‖((a, a) : E × E)‖ = ‖a‖ := by
  rw [Prod.norm_def, max_self]

theorem chipp_norm_zero_left {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (b : F) :
    ‖(((0 : E), b) : E × F)‖ = ‖b‖ := by
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

theorem chipp_dist_pair {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (x : E)
    (y y' : F) : dist ((x, y) : E × F) (x, y') = ‖y - y'‖ := by
  rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]

/-- bijectivity of the derivative of `(x, v) ↦ (x, Θ (x, v))` -/
theorem chipp_bij {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (D : E × F →L[ℝ] E)
    (hB : Function.Bijective (D.comp (ContinuousLinearMap.inr ℝ E F))) :
    Function.Bijective ((ContinuousLinearMap.fst ℝ E F).prod D) := by
  have hsplit : ∀ a : E, ∀ b : F, D (a, b) = D (a, 0) + D.comp (ContinuousLinearMap.inr ℝ E F) b := by
    intro a b
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add]
    simp
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [hsplit, hsplit a b', add_right_inj] at h2
    rw [hB.1 h2]
  · rintro ⟨a, y⟩
    obtain ⟨b, hb⟩ := hB.2 (y - D (a, 0))
    refine ⟨(a, b), ?_⟩
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst']
    rw [hsplit, hb]
    simp

theorem exists_contDiffOn_paramInverse_of_bijective_fderiv_aux {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (Θ : E × F → E) (hΘ : ContDiff ℝ ∞ Θ) (S : Set E)
    (hS : IsCompact S) (N : Set E) (hN : IsOpen N) (hSN : S ⊆ N) (hΘ0 : ∀ x ∈ N, Θ (x, 0) = x)
    (hbij : ∀ x ∈ S, Function.Bijective (fderiv ℝ (fun v => Θ (x, v)) 0)) :
    ∃ (r η L : ℝ) (ψ : E × E → F) (W : Set (E × E)), 0 < r ∧ 0 < η ∧ 0 ≤ L ∧ IsOpen W ∧
      ContDiffOn ℝ ∞ ψ W ∧
      (∀ x ∈ S, ∀ y : E, ‖y - x‖ < η → (x, y) ∈ W ∧ Θ (x, ψ (x, y)) = y ∧
        ‖ψ (x, y)‖ ≤ L * ‖y - x‖ ∧
        ∀ a b : E, ‖fderiv ℝ ψ (x, y) (a, b)‖ ≤ L * (‖y - x‖ * ‖a‖ + ‖b - a‖)) ∧
      ∀ x ∈ S, ∀ v : F, ‖v‖ < r → ψ (x, Θ (x, v)) = v := by
  set f : E × F → E × E := fun q => (q.1, Θ q) with hf
  have hfc : ContDiff ℝ ∞ f := contDiff_fst.prodMk hΘ
  have hΘd : Differentiable ℝ Θ := hΘ.differentiable (by simp)
  set K : Set (E × F) := S ×ˢ {0} with hK
  have hKc : IsCompact K := hS.prod isCompact_singleton
  have hinj : Set.InjOn f K := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩ ⟨x', v'⟩ ⟨hx', hv'⟩ h
    simp only [Set.mem_singleton_iff] at hv hv'
    have := congrArg Prod.fst h
    simp only [hf] at this
    rw [this, hv, hv']
  have hfbij : ∀ q ∈ K, Function.Bijective (fderiv ℝ f q) := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    simp only [Set.mem_singleton_iff] at hv
    subst hv
    have hD : HasFDerivAt Θ (fderiv ℝ Θ (x, 0)) (x, 0) := (hΘd _).hasFDerivAt
    have hfd : fderiv ℝ f (x, 0) = (ContinuousLinearMap.fst ℝ E F).prod (fderiv ℝ Θ (x, 0)) :=
      (hasFDerivAt_fst.prodMk hD).fderiv
    have hpart : fderiv ℝ (fun v => Θ (x, v)) 0 =
        (fderiv ℝ Θ (x, 0)).comp (ContinuousLinearMap.inr ℝ E F) :=
      (hD.comp (0 : F) (hasFDerivAt_prodMk_right x 0)).fderiv
    rw [hfd]
    exact chipp_bij _ (hpart ▸ hbij x hx)
  obtain ⟨O, W, g, hO, hKO, -, hW, hfO, hgW, hgf, hfg, hgc, -⟩ :=
    exists_contDiffOn_inverse_of_injOn_of_bijective_fderiv f Set.univ isOpen_univ
      hfc.contDiffOn K hKc (Set.subset_univ _) hinj hfbij
  set ψ : E × E → F := fun y => (g y).2 with hψ
  have hψc : ContDiffOn ℝ ∞ ψ W := contDiff_snd.comp_contDiffOn hgc
  -- uniqueness radius
  obtain ⟨r, hr, hrO⟩ := hKc.exists_thickening_subset_open hO hKO
  have hmemO : ∀ x ∈ S, ∀ v : F, ‖v‖ < r → (x, v) ∈ O := by
    intro x hx v hv
    apply hrO
    rw [mem_thickening_iff]
    refine ⟨(x, 0), ⟨hx, rfl⟩, ?_⟩
    rw [chipp_dist_pair, sub_zero]; exact hv
  have huniq : ∀ x ∈ S, ∀ v : F, ‖v‖ < r → ψ (x, Θ (x, v)) = v := by
    intro x hx v hv
    show (g (f (x, v))).2 = v
    rw [hgf _ (hmemO x hx v hv)]
  -- `ψ` vanishes on the diagonal near `S`
  set N' : Set E := N ∩ (fun x => (x, (0 : F))) ⁻¹' O with hN'
  have hN'o : IsOpen N' := hN.inter (hO.preimage (continuous_id.prodMk continuous_const))
  have hSN' : S ⊆ N' := fun x hx => ⟨hSN hx, hKO ⟨hx, rfl⟩⟩
  have hdiag0 : ∀ x ∈ N', ψ (x, x) = 0 := by
    intro x hx
    have h1 : f (x, 0) = (x, x) := by simp only [hf, hΘ0 x hx.1]
    show (g (x, x)).2 = 0
    rw [← h1, hgf _ hx.2]
  have hdiagW : ∀ x ∈ N', (x, x) ∈ W := by
    intro x hx
    have h1 : f (x, 0) = (x, x) := by simp only [hf, hΘ0 x hx.1]
    rw [← h1]; exact hfO hx.2
  set Δ : Set (E × E) := (fun x => (x, x)) '' S with hΔ
  have hΔc : IsCompact Δ := hS.image (continuous_id.prodMk continuous_id)
  have hΔW : Δ ⊆ W := by rintro _ ⟨x, hx, rfl⟩; exact hdiagW x (hSN' hx)
  obtain ⟨η, hη, hηW⟩ := hΔc.exists_cthickening_subset_open hW hΔW
  have hCc : IsCompact (cthickening η Δ) := hΔc.cthickening
  have hψ1 : ContDiffOn ℝ ∞ (fderiv ℝ ψ) W := hψc.fderiv_of_isOpen hW (m := ∞) le_rfl
  obtain ⟨M₁₀, hM₁₀⟩ := hCc.exists_bound_of_continuousOn
    ((hψc.continuousOn_fderiv_of_isOpen hW (by simp)).mono hηW)
  obtain ⟨M₂₀, hM₂₀⟩ := hCc.exists_bound_of_continuousOn
    ((hψ1.continuousOn_fderiv_of_isOpen hW (by simp)).mono hηW)
  set L := max (max M₁₀ M₂₀) 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  have hM₁ : ∀ q ∈ cthickening η Δ, ‖fderiv ℝ ψ q‖ ≤ L :=
    fun q hq => (hM₁₀ q hq).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hM₂ : ∀ q ∈ cthickening η Δ, ‖fderiv ℝ (fderiv ℝ ψ) q‖ ≤ L :=
    fun q hq => (hM₂₀ q hq).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨r, η, L, ψ, W, hr, hη, hL0, hW, hψc, ?_, huniq⟩
  intro x hx y hy
  have hBC : ball ((x, x) : E × E) η ⊆ cthickening η Δ := by
    intro q hq
    apply thickening_subset_cthickening
    rw [mem_thickening_iff]
    exact ⟨(x, x), ⟨x, hx, rfl⟩, hq⟩
  have hBW : ball ((x, x) : E × E) η ⊆ W := hBC.trans hηW
  have hxy : (x, y) ∈ ball ((x, x) : E × E) η := by
    rw [mem_ball, chipp_dist_pair]; exact hy
  have hxx : (x, x) ∈ ball ((x, x) : E × E) η := mem_ball_self hη
  have hWxy : (x, y) ∈ W := hBW hxy
  have hdiff : ∀ q ∈ ball ((x, x) : E × E) η, DifferentiableAt ℝ ψ q :=
    fun q hq => (hψc.differentiableOn (by simp) q (hBW hq)).differentiableAt
      (hW.mem_nhds (hBW hq))
  have hdiff1 : ∀ q ∈ ball ((x, x) : E × E) η, DifferentiableAt ℝ (fderiv ℝ ψ) q :=
    fun q hq => (hψ1.differentiableOn (by simp) q (hBW hq)).differentiableAt
      (hW.mem_nhds (hBW hq))
  have hnorm : ‖((x, y) : E × E) - (x, x)‖ = ‖y - x‖ := by
    rw [← dist_eq_norm, chipp_dist_pair]
  refine ⟨hWxy, ?_, ?_, ?_⟩
  · have h1 := hfg _ hWxy
    have h2 : (g (x, y)).1 = x := by
      have := congrArg Prod.fst h1; simpa [hf] using this
    have h3 := congrArg Prod.snd h1
    simp only [hf] at h3
    have hg : g (x, y) = (x, (g (x, y)).2) := Prod.ext h2 rfl
    rw [hg] at h3
    exact h3
  · have hmv := (convex_ball ((x, x) : E × E) η).norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun q hq => hM₁ q (hBC hq)) hxx hxy
    rw [hdiag0 x (hSN' hx), sub_zero, hnorm] at hmv
    exact hmv
  · intro a b
    have hmv := (convex_ball ((x, x) : E × E) η).norm_image_sub_le_of_norm_fderiv_le hdiff1
      (fun q hq => hM₂ q (hBC hq)) hxx hxy
    rw [hnorm] at hmv
    -- the derivative kills the diagonal direction at `(x, x)`
    have hzero : fderiv ℝ ψ (x, x) (a, a) = 0 := by
      have hev : (fun x' => ψ (x', x')) =ᶠ[𝓝 x] fun _ => (0 : F) := by
        filter_upwards [hN'o.mem_nhds (hSN' hx)] with x' hx' using hdiag0 x' hx'
      have hdg : HasFDerivAt (fun x' : E => ((x', x') : E × E))
          ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_id x)
      have hd : HasFDerivAt (fun x' => ψ (x', x'))
          ((fderiv ℝ ψ (x, x)).comp ((ContinuousLinearMap.id ℝ E).prod
            (ContinuousLinearMap.id ℝ E))) x :=
        HasFDerivAt.comp (g := ψ) (f := fun x' : E => ((x', x') : E × E)) x
          (hdiff (x, x) hxx).hasFDerivAt hdg
      have h0 : fderiv ℝ (fun x' => ψ (x', x')) x = 0 := by
        rw [hev.fderiv_eq]; exact fderiv_const_apply _
      rw [hd.fderiv] at h0
      have := congrArg (fun T : E →L[ℝ] F => T a) h0
      simpa using this
    have hsplit : fderiv ℝ ψ (x, y) (a, b) =
        (fderiv ℝ ψ (x, y) - fderiv ℝ ψ (x, x)) (a, a) + fderiv ℝ ψ (x, y) (0, b - a) := by
      rw [ContinuousLinearMap.sub_apply, hzero, sub_zero, ← map_add]
      simp
    rw [hsplit]
    have hA : ‖(fderiv ℝ ψ (x, y) - fderiv ℝ ψ (x, x)) (a, a)‖ ≤ L * ‖y - x‖ * ‖a‖ := by
      refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      rw [chipp_norm_diag]
      exact mul_le_mul_of_nonneg_right hmv (norm_nonneg _)
    have hB : ‖fderiv ℝ ψ (x, y) (0, b - a)‖ ≤ L * ‖b - a‖ := by
      refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      rw [chipp_norm_zero_left]
      exact mul_le_mul_of_nonneg_right (hM₁ _ (hBC hxy)) (norm_nonneg _)
    calc _ ≤ ‖(fderiv ℝ ψ (x, y) - fderiv ℝ ψ (x, x)) (a, a)‖ + ‖fderiv ℝ ψ (x, y) (0, b - a)‖ :=
          norm_add_le _ _
      _ ≤ L * ‖y - x‖ * ‖a‖ + L * ‖b - a‖ := add_le_add hA hB
      _ = L * (‖y - x‖ * ‖a‖ + ‖b - a‖) := by ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open Topology
open scoped ContDiff

theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (Θ : E × F → E) (hΘ : ContDiff ℝ ∞ Θ) (S : Set E) (hS : IsCompact S)
    (N : Set E) (hN : IsOpen N) (hSN : S ⊆ N) (hΘ0 : ∀ x ∈ N, Θ (x, 0) = x)
    (hbij : ∀ x ∈ S, Function.Bijective (fderiv ℝ (fun v => Θ (x, v)) 0)) :
    ∃ (r η L : ℝ) (ψ : E × E → F) (W : Set (E × E)), 0 < r ∧ 0 < η ∧ 0 ≤ L ∧ IsOpen W ∧
      ContDiffOn ℝ ∞ ψ W ∧
      (∀ x ∈ S, ∀ y : E, ‖y - x‖ < η → (x, y) ∈ W ∧ Θ (x, ψ (x, y)) = y ∧
        ‖ψ (x, y)‖ ≤ L * ‖y - x‖ ∧
        ∀ a b : E, ‖fderiv ℝ ψ (x, y) (a, b)‖ ≤ L * (‖y - x‖ * ‖a‖ + ‖b - a‖)) ∧
      ∀ x ∈ S, ∀ v : F, ‖v‖ < r → ψ (x, Θ (x, v)) = v :=
  exists_contDiffOn_paramInverse_of_bijective_fderiv_aux Θ hΘ S hS N hN hSN hΘ0 hbij
