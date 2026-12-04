-- Prove2me | solution 1 for FiniteEnergyPlane.eLpNorm_fderiv_fderiv_halfBall_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T11:39:38.479163+00:00
-- url     : https://prove2.me/submissions/404f4cb0-3bbf-44df-95ab-cf5e438bc713

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_09.hex_0b.Thm_FiniteEnergyPlane_cutoff_regular_halfPlane
import Theorems.hex_04.hex_71.Thm_FiniteEnergyPlane_fderivWithin_apply_one_mem_of_forall_real_mem
import Theorems.hex_8f.hex_45.Thm_JHolomorphic_isJHolomorphicOn_tangent
import Theorems.hex_59.hex_41.Thm_JHolomorphic_norm_le_norm_apply_one_add_norm_apply_I
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem halfBallLoc_uniqueDiffOn (x₀ r : ℝ) (hr : 0 < r) :
    UniqueDiffOn ℝ (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}) := by
  refine uniqueDiffOn_convex ((convex_ball _ _).inter (convex_halfSpace_im_ge 0)) ?_
  set w : ℂ := (x₀ : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I with hw
  refine ⟨w, mem_interior.2 ⟨ball w (r / 2), fun y hy => ⟨?_, ?_⟩, isOpen_ball,
    mem_ball_self (by linarith)⟩⟩
  · have h1 : dist w (x₀ : ℂ) = r / 2 := by
      rw [Complex.dist_of_re_eq (by simp [hw]), Real.dist_eq]
      simp [hw, abs_of_nonneg (by linarith : (0:ℝ) ≤ r / 2)]
    have : dist y w < r / 2 := hy
    show dist y x₀ < r
    linarith [dist_triangle y w x₀]
  · have h1 := Complex.abs_im_le_norm (y - w)
    rw [Complex.sub_im, ← dist_eq_norm] at h1
    have hwim : w.im = r / 2 := by simp [hw]
    have : dist y w < r / 2 := hy
    show 0 ≤ y.im
    linarith [neg_abs_le (y.im - w.im)]

set_option maxHeartbeats 4000000 in
theorem eLpNorm_fderiv_fderiv_halfBall_le_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) (CF CK : ℝ) (hCF : 0 ≤ CF)
    (hCK : 0 ≤ CK) (L : Submodule ℝ E) (J₀ : E →L[ℝ] E)
    (hF : ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal CF * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}))
    (hK : ∀ (c ρ : ℝ), 0 < ρ → ∀ ξ : ℂ → E, ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → tsupport ξ ⊆ ball (c : ℂ) ρ →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      ∀ z : ℂ, 0 ≤ z.im → ‖ξ z‖ₑ ≤ ENNReal.ofReal (CK * ρ ^ (1 - 2 / p)) *
        (eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im})))
    (x₀ r : ℝ) (hr : 0 < r) (u : ℂ → E)
    (hu : ContDiffOn ℝ ∞ u (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}))
    (huL : ∀ x : ℝ, (x : ℂ) ∈ ball (x₀ : ℂ) r → u x ∈ L)
    (Jc : E → E →L[ℝ] E) (O : Set E) (hJc : JHolomorphic.IsAlmostComplexOn Jc O)
    (huO : Set.MapsTo u (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}) O)
    (hhol : JHolomorphic.IsJHolomorphicOn Jc (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}) u)
    (β : ℂ → ℝ) (hβ : ContDiff ℝ ∞ β) (hβs : tsupport β ⊆ ball (x₀ : ℂ) r)
    (hβ1 : ∀ z ∈ ball (x₀ : ℂ) (r / 2), β z = 1) (Bβ : ℝ) (hBβ : ∀ z, ‖fderiv ℝ β z‖ ≤ Bβ)
    (η Λ A M : ℝ) (hη0 : 0 ≤ η) (hΛ0 : 0 ≤ Λ) (hA0 : 0 ≤ A) (hM0 : 0 ≤ M)
    (hη : ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ‖J₀ - Jc (u z)‖ ≤ η)
    (hΛ : ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ‖fderiv ℝ Jc (u z)‖ ≤ Λ)
    (hA : ‖J₀‖ ≤ A)
    (hM : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im})) ≤ ENNReal.ofReal M)
    (hs1 : CF * η ≤ 1 / 4) (hs2 : CF * Λ * (CK * r ^ (1 - 2 / p)) * M ≤ 1 / 4) :
    eLpNorm (fderiv ℝ (fderiv ℝ u)) (ENNReal.ofReal p)
        (volume.restrict (ball (x₀ : ℂ) (r / 2) ∩ {z : ℂ | 0 < z.im})) ≤
      ENNReal.ofReal (4 * (CF * (Bβ * (1 + A + η) * M)) *
        (1 + A + η + Λ * (CK * r ^ (1 - 2 / p)) * M)) := by
  have hp0 : 0 < p := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hBβ0 : 0 ≤ Bβ := (norm_nonneg _).trans (hBβ 0)
  set q := ENNReal.ofReal p with hqdef
  have hHo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hHm : MeasurableSet {z : ℂ | 0 < z.im} := hHo.measurableSet
  have hVo : IsOpen (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}) := isOpen_ball.inter hHo
  have hVm : MeasurableSet (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}) := hVo.measurableSet
  have hVB : ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im} ⊆ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} :=
    fun z hz => ⟨hz.1, le_of_lt (show (0:ℝ) < z.im from hz.2)⟩
  have huniq := halfBallLoc_uniqueDiffOn x₀ r hr
  have hw1 : ContDiffOn ℝ 1
      (fun y => fderivWithin ℝ u (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}) y 1)
      (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}) :=
    (hu.fderivWithin huniq (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiffOn_const
  have hu2 : ContDiffOn ℝ 2 u (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}) :=
    (hu.mono hVB).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hDu : ContDiffOn ℝ ∞ (fderiv ℝ u) (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}) :=
    (hu.mono hVB).fderiv_of_isOpen hVo
      (show (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞) from le_of_eq (by norm_cast))
  have hw'C : ContDiffOn ℝ ∞ (fun y => fderiv ℝ u y 1) (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}) :=
    hDu.clm_apply contDiffOn_const
  have hwV : ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im},
      (fun y => fderivWithin ℝ u (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}) y 1) =ᶠ[𝓝 z]
        (fun y => fderiv ℝ u y 1) := fun z hz => by
    filter_upwards [hVo.mem_nhds hz] with y hy
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hVo.mem_nhds hy) hVB)]
  -- the cutoff
  set ξ : ℂ → E := fun y =>
    β y • fderivWithin ℝ u (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}) y 1 with hξdef
  obtain ⟨hcs, hcont, hcd, hmem⟩ := cutoff_regular_halfPlane q x₀ r hr _ hw1 β
    (hβ.of_le (by exact_mod_cast le_top)) hβs
  have hξξ' : ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im},
      ξ =ᶠ[𝓝 z] (fun y => β y • fderiv ℝ u y 1) := fun z hz =>
    (hwV z hz).mono fun y hy => by
      exact congrArg (fun v => β y • v) hy
  have hξeq : ∀ y ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ξ y = β y • fderiv ℝ u y 1 :=
    fun y hy => (hξξ' y hy).eq_of_nhds
  have hξsupp : tsupport ξ ⊆ ball (x₀ : ℂ) r := (tsupport_smul_subset_left _ _).trans hβs
  have hξ0 : ∀ z, z ∉ ball (x₀ : ℂ) r → fderiv ℝ ξ z = 0 := fun z hz => by
    have : z ∉ tsupport (fderiv ℝ ξ) := fun h => hz (hξsupp (tsupport_fderiv_subset ℝ h))
    exact image_eq_zero_of_notMem_tsupport this
  have hξL : ∀ x : ℝ, ξ x ∈ L := by
    intro x
    by_cases hx : (x : ℂ) ∈ ball (x₀ : ℂ) r
    · refine L.smul_mem _ ?_
      have hρ : 0 < r - dist (x : ℂ) x₀ := by rw [mem_ball] at hx; linarith
      refine fderivWithin_apply_one_mem_of_forall_real_mem L _ u x (r - dist (x : ℂ) x₀) hρ
        (fun z hz => ⟨ball_subset_ball' (le_of_eq (by ring)) hz.1, hz.2⟩)
        (hu.differentiableOn (by simp) x ⟨hx, by simp⟩) (fun t ht => huL t
          (ball_subset_ball' (le_of_eq (by ring)) ht))
    · have h0 : β x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hβs h))
      show β x • _ ∈ L
      rw [h0, zero_smul]; exact L.zero_mem
  -- the differentiated equation
  have heq : ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im},
      fderiv ℝ (fun y => fderiv ℝ u y 1) z 1 +
        (Jc (u z) (fderiv ℝ (fun y => fderiv ℝ u y 1) z Complex.I) +
          fderiv ℝ Jc (u z) (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I)) = 0 := by
    intro z hz
    have hT := (JHolomorphic.isJHolomorphicOn_tangent Jc O hJc _ hVo u hu2 hhol huO 1 z hz).2
    have hd1 : DifferentiableAt ℝ u z :=
      (hu2.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hz)
    have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ u y 1) z :=
      (hw'C.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hz)
    unfold JHolomorphic.dbarJ at hT
    rw [hd1.fderiv_prodMk hd2] at hT
    have := congrArg Prod.snd hT
    simpa using this
  -- the derivative of `ξ` inside
  have hdg : ∀ y ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ∀ a : ℂ, fderiv ℝ ξ y a =
      β y • fderiv ℝ (fun y => fderiv ℝ u y 1) y a + fderiv ℝ β y a • fderiv ℝ u y 1 := by
    intro y hy a
    rw [(hξξ' y hy).fderiv_eq]
    have hξd : DifferentiableAt ℝ (fun y => fderiv ℝ u y 1) y :=
      (hw'C.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hy)
    have hβd : DifferentiableAt ℝ β y := hβ.differentiable (by simp) y
    rw [show fderiv ℝ (fun y => β y • fderiv ℝ u y 1) y =
        β y • fderiv ℝ (fun y => fderiv ℝ u y 1) y +
          (fderiv ℝ β y).smulRight (fderiv ℝ u y 1) from
      (hβd.hasFDerivAt.smul hξd.hasFDerivAt).fderiv]
    simp
  -- finiteness
  set μ := volume.restrict {z : ℂ | 0 < z.im} with hμ
  set Xs := eLpNorm (fun z => fderiv ℝ ξ z 1) q μ with hXs
  set Xt := eLpNorm (fun z => fderiv ℝ ξ z Complex.I) q μ with hXt
  have hXs_top : Xs ≠ ⊤ := (hmem 1).eLpNorm_lt_top.ne
  have hXt_top : Xt ≠ ⊤ := (hmem Complex.I).eLpNorm_lt_top.ne
  set Xr : ℝ := (Xs + Xt).toReal with hXr
  have hX : Xs + Xt = ENNReal.ofReal Xr := (ENNReal.ofReal_toReal (by finiteness)).symm
  have hXr0 : 0 ≤ Xr := ENNReal.toReal_nonneg
  -- the sup bound
  set G : ℝ := CK * r ^ (1 - 2 / p) * Xr with hGdef
  have hG0 : 0 ≤ G := by positivity
  have hgG : ∀ z : ℂ, 0 ≤ z.im → ‖ξ z‖ ≤ G := by
    intro z hz
    have h := hK x₀ r hr ξ hcont hcd hξsupp (hmem 1) (hmem Complex.I) z hz
    rw [hX, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm_eq_enorm,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact h
  -- pointwise bound
  set c : ℝ := Bβ * (1 + A + η) + Λ * G with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im},
      ‖fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I)‖ ≤
        c * ‖fderiv ℝ u z‖ + η * ‖fderiv ℝ ξ z Complex.I‖ := by
    intro z hz
    have hs := hdg z hz 1
    have ht := hdg z hz Complex.I
    have hE := heq z hz
    have hgz := hξeq z hz
    set bs := fderiv ℝ β z 1
    set bt := fderiv ℝ β z Complex.I
    set ξs := fderiv ℝ (fun y => fderiv ℝ u y 1) z 1
    set ξt := fderiv ℝ (fun y => fderiv ℝ u y 1) z Complex.I
    set ut := fderiv ℝ u z Complex.I
    set w0 := fderiv ℝ u z 1
    set D := fderiv ℝ Jc (u z)
    have hξs : ξs = -(Jc (u z) ξt + D w0 ut) := eq_neg_of_add_eq_zero_left hE
    have hid : fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I) =
        bs • w0 + bt • J₀ w0 + (J₀ - Jc (u z)) (fderiv ℝ ξ z Complex.I) -
          bt • (J₀ - Jc (u z)) w0 - D (ξ z) ut := by
      rw [hgz, hs, ht, hξs]
      simp only [map_add, map_smul, map_neg, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      module
    have hbs : |bs| ≤ Bβ := by
      have := (fderiv ℝ β z).le_opNorm 1
      rw [norm_one, mul_one, Real.norm_eq_abs] at this
      exact this.trans (hBβ z)
    have hbt : |bt| ≤ Bβ := by
      have := (fderiv ℝ β z).le_opNorm Complex.I
      rw [Complex.norm_I, mul_one, Real.norm_eq_abs] at this
      exact this.trans (hBβ z)
    have hξn : ‖w0‖ ≤ ‖fderiv ℝ u z‖ := by
      have := (fderiv ℝ u z).le_opNorm 1
      rwa [norm_one, mul_one] at this
    have hut : ‖ut‖ ≤ ‖fderiv ℝ u z‖ := by
      have := (fderiv ℝ u z).le_opNorm Complex.I
      rwa [Complex.norm_I, mul_one] at this
    have hηz := hη z hz
    have hΛz := hΛ z hz
    have hJ₀ξ : ‖J₀ w0‖ ≤ A * ‖w0‖ :=
      (J₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have hdiff1 : ‖(J₀ - Jc (u z)) (fderiv ℝ ξ z Complex.I)‖ ≤
        η * ‖fderiv ℝ ξ z Complex.I‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hηz (norm_nonneg _))
    have hdiff2 : ‖(J₀ - Jc (u z)) w0‖ ≤ η * ‖w0‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hηz (norm_nonneg _))
    have hDn : ‖D (ξ z) ut‖ ≤ Λ * G * ‖fderiv ℝ u z‖ := by
      refine (D.le_opNorm₂ _ _).trans ?_
      have := hgG z (le_of_lt (show (0:ℝ) < z.im from hz.2))
      calc ‖D‖ * ‖ξ z‖ * ‖ut‖ ≤ Λ * G * ‖fderiv ℝ u z‖ := by gcongr
        _ = _ := rfl
    rw [hid]
    have t1 : ‖bs • w0‖ ≤ Bβ * ‖w0‖ := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr
    have t2 : ‖bt • J₀ w0‖ ≤ Bβ * (A * ‖w0‖) := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr
    have t4 : ‖bt • (J₀ - Jc (u z)) w0‖ ≤ Bβ * (η * ‖w0‖) := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr
    have tri : ‖bs • w0 + bt • J₀ w0 + (J₀ - Jc (u z)) (fderiv ℝ ξ z Complex.I) -
          bt • (J₀ - Jc (u z)) w0 - D (ξ z) ut‖ ≤
        ‖bs • w0‖ + ‖bt • J₀ w0‖ + ‖(J₀ - Jc (u z)) (fderiv ℝ ξ z Complex.I)‖ +
          ‖bt • (J₀ - Jc (u z)) w0‖ + ‖D (ξ z) ut‖ := by
      have h1 := norm_sub_le (bs • w0 + bt • J₀ w0 +
        (J₀ - Jc (u z)) (fderiv ℝ ξ z Complex.I) - bt • (J₀ - Jc (u z)) w0) (D (ξ z) ut)
      have h2 := norm_sub_le (bs • w0 + bt • J₀ w0 +
        (J₀ - Jc (u z)) (fderiv ℝ ξ z Complex.I)) (bt • (J₀ - Jc (u z)) w0)
      have h3 := norm_add_le (bs • w0 + bt • J₀ w0)
        ((J₀ - Jc (u z)) (fderiv ℝ ξ z Complex.I))
      have h4 := norm_add_le (bs • w0) (bt • J₀ w0)
      linarith
    have hξ1 : Bβ * (1 + A + η) * ‖w0‖ ≤ Bβ * (1 + A + η) * ‖fderiv ℝ u z‖ := by gcongr
    rw [hcdef]
    nlinarith
  -- the right-hand side
  set Φ : ℂ → E := fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I) with hΦ
  have hm1 : AEStronglyMeasurable ((ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}).indicator
      (fun z => c * ‖fderiv ℝ u z‖)) μ :=
    (((measurable_fderiv ℝ u).norm.const_mul c).indicator hVm).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun z => η * ‖fderiv ℝ ξ z Complex.I‖) μ := by
    borelize E
    exact ((measurable_fderiv_apply_const ℝ ξ Complex.I).norm.const_mul η).aestronglyMeasurable
  have hY : eLpNorm Φ q μ ≤ ENNReal.ofReal c * ENNReal.ofReal M + ENNReal.ofReal η * Xt := by
    calc eLpNorm Φ q μ
        ≤ eLpNorm (fun z => (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}).indicator
            (fun z => c * ‖fderiv ℝ u z‖) z + η * ‖fderiv ℝ ξ z Complex.I‖) q μ := by
          refine eLpNorm_mono_ae ?_
          filter_upwards [ae_restrict_mem hHm] with z hzH
          have hnn : 0 ≤ (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}).indicator
              (fun z => c * ‖fderiv ℝ u z‖) z + η * ‖fderiv ℝ ξ z Complex.I‖ :=
            add_nonneg (indicator_nonneg (fun _ _ => by positivity) _) (by positivity)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          by_cases hzV : z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}
          · rw [indicator_of_mem hzV]; exact hpt z hzV
          · have hzb : z ∉ ball (x₀ : ℂ) r := fun h => hzV ⟨h, hzH⟩
            have : Φ z = 0 := by simp [hΦ, hξ0 z hzb]
            rw [this, norm_zero]; exact hnn
      _ ≤ eLpNorm ((ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}).indicator
            (fun z => c * ‖fderiv ℝ u z‖)) q μ +
            eLpNorm (fun z => η * ‖fderiv ℝ ξ z Complex.I‖) q μ :=
          eLpNorm_add_le hm1 hm2 hq1
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal M + ENNReal.ofReal η * Xt := by
          gcongr ?_ + ?_
          · rw [eLpNorm_indicator_eq_eLpNorm_restrict hVm, hμ, Measure.restrict_restrict hVm,
              inter_eq_left.2 inter_subset_right,
              show (fun z => c * ‖fderiv ℝ u z‖) = c • fun z => ‖fderiv ℝ u z‖ from rfl,
              eLpNorm_const_smul, eLpNorm_norm (fderiv ℝ u), Real.enorm_eq_ofReal hc0]
            gcongr
          · rw [show (fun z => η * ‖fderiv ℝ ξ z Complex.I‖) =
                η • fun z => ‖fderiv ℝ ξ z Complex.I‖ from rfl,
              eLpNorm_const_smul, eLpNorm_norm (fun z => fderiv ℝ ξ z Complex.I),
              Real.enorm_eq_ofReal hη0]
  have hXle : Xs + Xt ≤
      ENNReal.ofReal CF * (ENNReal.ofReal c * ENNReal.ofReal M + ENNReal.ofReal η * Xt) :=
    (hF ξ hcs hcont hcd hξL (hmem 1) (hmem Complex.I)).trans (by gcongr)
  have key : ENNReal.ofReal Xr ≤ ENNReal.ofReal (CF * (c * M + η * Xr)) := by
    have hR : ENNReal.ofReal (CF * (c * M + η * Xr)) = ENNReal.ofReal CF *
        (ENNReal.ofReal c * ENNReal.ofReal M + ENNReal.ofReal η * ENNReal.ofReal Xr) := by
      have h1 : 0 ≤ c * M := by positivity
      have h2 : 0 ≤ η * Xr := by positivity
      rw [ENNReal.ofReal_mul hCF, ENNReal.ofReal_add h1 h2, ENNReal.ofReal_mul hc0,
        ENNReal.ofReal_mul hη0]
    rw [hR, ← hX]
    exact hXle.trans (by gcongr; exact le_add_self)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  have e1 : CF * (c * M + η * Xr) = CF * (Bβ * (1 + A + η) * M) +
      (CF * Λ * (CK * r ^ (1 - 2 / p)) * M) * Xr + (CF * η) * Xr := by
    rw [hcdef, hGdef]; ring
  have h1 : (CF * Λ * (CK * r ^ (1 - 2 / p)) * M) * Xr ≤ 1 / 4 * Xr :=
    mul_le_mul_of_nonneg_right hs2 hXr0
  have h2 : (CF * η) * Xr ≤ 1 / 4 * Xr := mul_le_mul_of_nonneg_right hs1 hXr0
  have hfin : Xr ≤ 2 * (CF * (Bβ * (1 + A + η) * M)) := by linarith
  -- second derivatives on the smaller half-ball
  have hV'V : ball (x₀ : ℂ) (r / 2) ∩ {z : ℂ | 0 < z.im} ⊆ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im} :=
    fun z hz => ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  have hV'm : MeasurableSet (ball (x₀ : ℂ) (r / 2) ∩ {z : ℂ | 0 < z.im}) :=
    measurableSet_ball.inter hHm
  have hloc : ∀ z ∈ ball (x₀ : ℂ) (r / 2) ∩ {z : ℂ | 0 < z.im}, ∀ a : ℂ,
      fderiv ℝ (fun y => fderiv ℝ u y 1) z a = fderiv ℝ ξ z a := by
    intro z hz a
    have hev : ξ =ᶠ[𝓝 z] (fun y => fderiv ℝ u y 1) := by
      filter_upwards [hξξ' z (hV'V hz), isOpen_ball.mem_nhds hz.1] with y hy hy'
      simp only [hy, hβ1 y hy', one_smul]
    rw [hev.fderiv_eq]
  have hwz : ∀ z ∈ ball (x₀ : ℂ) (r / 2) ∩ {z : ℂ | 0 < z.im}, ‖fderiv ℝ u z 1‖ ≤ G := by
    intro z hz
    have h := hgG z (le_of_lt (show (0:ℝ) < z.im from hz.2))
    rwa [hξeq z (hV'V hz), hβ1 z hz.1, one_smul] at h
  have hut : ∀ y ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im},
      fderiv ℝ u y Complex.I = Jc (u y) (fderiv ℝ u y 1) := by
    intro y hy
    have h := (hhol y hy).2
    unfold JHolomorphic.dbarJ at h
    have hsq := hJc.2.2 (u y) (huO hy)
    have hb : Jc (u y) (fderiv ℝ u y Complex.I) = -fderiv ℝ u y 1 := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
    rw [← neg_neg (fderiv ℝ u y 1), ← hb, map_neg, ← ContinuousLinearMap.comp_apply, hsq]
    simp
  have hdut : ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ∀ a : ℂ,
      fderiv ℝ (fun y => fderiv ℝ u y Complex.I) z a =
        Jc (u z) (fderiv ℝ (fun y => fderiv ℝ u y 1) z a) +
          fderiv ℝ Jc (u z) (fderiv ℝ u z a) (fderiv ℝ u z 1) := by
    intro z hz a
    have hev : (fun y => fderiv ℝ u y Complex.I) =ᶠ[𝓝 z]
        fun y => Jc (u y) (fderiv ℝ u y 1) := by
      filter_upwards [hVo.mem_nhds hz] with y hy; exact hut y hy
    rw [hev.fderiv_eq]
    have hud : DifferentiableAt ℝ u z :=
      (hu2.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hz)
    have hJd : DifferentiableAt ℝ Jc (u z) :=
      (hJc.2.1.contDiffAt (hJc.1.mem_nhds (huO hz))).differentiableAt (by simp)
    have hcd' : DifferentiableAt ℝ (fun y => Jc (u y)) z := hJd.comp z hud
    have hwd : DifferentiableAt ℝ (fun y => fderiv ℝ u y 1) z :=
      (hw'C.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hz)
    rw [fderiv_clm_apply hcd' hwd, fderiv_fun_comp z hJd hud]
    simp
  have hJn : ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ‖Jc (u z)‖ ≤ A + η := by
    intro z hz
    have h := norm_sub_le J₀ (J₀ - Jc (u z))
    rw [sub_sub_cancel] at h
    linarith [hη z hz]
  have hD2 : ∀ z ∈ ball (x₀ : ℂ) (r / 2) ∩ {z : ℂ | 0 < z.im}, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤
      (1 + A + η) * (‖fderiv ℝ ξ z 1‖ + ‖fderiv ℝ ξ z Complex.I‖) +
        2 * (Λ * G) * ‖fderiv ℝ u z‖ := by
    intro z hz
    have hzV := hV'V hz
    have hdd : DifferentiableAt ℝ (fderiv ℝ u) z :=
      (hDu.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hzV)
    have happ : ∀ a b : ℂ,
        fderiv ℝ (fderiv ℝ u) z a b = fderiv ℝ (fun y => fderiv ℝ u y b) z a := by
      intro a b
      rw [fderiv_clm_apply hdd (differentiableAt_const b)]
      simp
    have hb : ∀ a : ℂ, ‖a‖ = 1 → ‖fderiv ℝ (fderiv ℝ u) z a‖ ≤
        (1 + A + η) * ‖fderiv ℝ ξ z a‖ + Λ * G * ‖fderiv ℝ u z‖ := by
      intro a ha
      refine (JHolomorphic.norm_le_norm_apply_one_add_norm_apply_I _).trans ?_
      rw [happ, happ, hdut z hzV a, hloc z hz a]
      have h1 : ‖fderiv ℝ Jc (u z) (fderiv ℝ u z a) (fderiv ℝ u z 1)‖ ≤
          Λ * G * ‖fderiv ℝ u z‖ := by
        refine ((fderiv ℝ Jc (u z)).le_opNorm₂ _ _).trans ?_
        have e1 : ‖fderiv ℝ u z a‖ ≤ ‖fderiv ℝ u z‖ := by
          have := (fderiv ℝ u z).le_opNorm a; rwa [ha, mul_one] at this
        have e2 := hwz z hz
        have e3 := hΛ z hzV
        calc ‖fderiv ℝ Jc (u z)‖ * ‖fderiv ℝ u z a‖ * ‖fderiv ℝ u z 1‖
            ≤ Λ * ‖fderiv ℝ u z‖ * G := by gcongr
          _ = Λ * G * ‖fderiv ℝ u z‖ := by ring
      have h2 : ‖Jc (u z) (fderiv ℝ ξ z a)‖ ≤ (A + η) * ‖fderiv ℝ ξ z a‖ :=
        ((Jc (u z)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hJn z hzV) (norm_nonneg _))
      have h3 := norm_add_le (Jc (u z) (fderiv ℝ ξ z a))
        (fderiv ℝ Jc (u z) (fderiv ℝ u z a) (fderiv ℝ u z 1))
      nlinarith [norm_nonneg (fderiv ℝ ξ z a)]
    have a1 := JHolomorphic.norm_le_norm_apply_one_add_norm_apply_I (fderiv ℝ (fderiv ℝ u) z)
    have b1 := hb 1 (by simp)
    have bI := hb Complex.I (by simp)
    nlinarith
  set μ' := volume.restrict (ball (x₀ : ℂ) (r / 2) ∩ {z : ℂ | 0 < z.im}) with hμ'
  have hmS : AEStronglyMeasurable (fun z => ‖fderiv ℝ ξ z 1‖) μ' := by
    borelize E; exact (measurable_fderiv_apply_const ℝ ξ 1).norm.aestronglyMeasurable
  have hmT : AEStronglyMeasurable (fun z => ‖fderiv ℝ ξ z Complex.I‖) μ' := by
    borelize E; exact (measurable_fderiv_apply_const ℝ ξ Complex.I).norm.aestronglyMeasurable
  have hmU : AEStronglyMeasurable (fun z => ‖fderiv ℝ u z‖) μ' :=
    (measurable_fderiv ℝ u).norm.aestronglyMeasurable
  have hμ'μ : μ' ≤ μ := Measure.restrict_mono inter_subset_right le_rfl
  have hS1 : eLpNorm (fun z => ‖fderiv ℝ ξ z 1‖) q μ' ≤ Xs := by
    rw [eLpNorm_norm (f := fun z => fderiv ℝ ξ z 1)]; exact eLpNorm_mono_measure _ hμ'μ
  have hT1 : eLpNorm (fun z => ‖fderiv ℝ ξ z Complex.I‖) q μ' ≤ Xt := by
    rw [eLpNorm_norm (f := fun z => fderiv ℝ ξ z Complex.I)]; exact eLpNorm_mono_measure _ hμ'μ
  have hU1 : eLpNorm (fun z => ‖fderiv ℝ u z‖) q μ' ≤ ENNReal.ofReal M := by
    rw [eLpNorm_norm (fderiv ℝ u)]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hV'V le_rfl)).trans hM
  have ha1 : 0 ≤ 1 + A + η := by positivity
  have ha2 : 0 ≤ 2 * (Λ * G) := by positivity
  calc eLpNorm (fderiv ℝ (fderiv ℝ u)) q μ'
      ≤ eLpNorm (fun z => (1 + A + η) * (‖fderiv ℝ ξ z 1‖ + ‖fderiv ℝ ξ z Complex.I‖) +
          2 * (Λ * G) * ‖fderiv ℝ u z‖) q μ' := by
        refine eLpNorm_mono_ae_real (F := ℂ →L[ℝ] ℂ →L[ℝ] E) (f := fderiv ℝ (fderiv ℝ u)) ?_
        filter_upwards [ae_restrict_mem hV'm] with z hz
        exact hD2 z hz
    _ ≤ eLpNorm (fun z => (1 + A + η) * (‖fderiv ℝ ξ z 1‖ + ‖fderiv ℝ ξ z Complex.I‖)) q μ' +
          eLpNorm (fun z => 2 * (Λ * G) * ‖fderiv ℝ u z‖) q μ' :=
        eLpNorm_add_le ((hmS.add hmT).const_mul _) (hmU.const_mul _) hq1
    _ ≤ ENNReal.ofReal (1 + A + η) * (Xs + Xt) +
          ENNReal.ofReal (2 * (Λ * G)) * ENNReal.ofReal M := by
        gcongr ?_ + ?_
        · rw [show (fun z => (1 + A + η) * (‖fderiv ℝ ξ z 1‖ + ‖fderiv ℝ ξ z Complex.I‖)) =
              (1 + A + η) • ((fun z => ‖fderiv ℝ ξ z 1‖) + fun z => ‖fderiv ℝ ξ z Complex.I‖)
              from rfl, eLpNorm_const_smul, Real.enorm_eq_ofReal ha1]
          gcongr
          exact (eLpNorm_add_le hmS hmT hq1).trans (add_le_add hS1 hT1)
        · rw [show (fun z => 2 * (Λ * G) * ‖fderiv ℝ u z‖) =
              (2 * (Λ * G)) • fun z => ‖fderiv ℝ u z‖ from rfl, eLpNorm_const_smul,
              Real.enorm_eq_ofReal ha2]
          gcongr
    _ = ENNReal.ofReal ((1 + A + η) * Xr + 2 * (Λ * G) * M) := by
        rw [hX, ← ENNReal.ofReal_mul ha1, ← ENNReal.ofReal_mul ha2,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hP : 0 ≤ Λ * (CK * r ^ (1 - 2 / p)) * M := by positivity
        have hk : 0 ≤ CF * (Bβ * (1 + A + η) * M) := by positivity
        have e : (1 + A + η) * Xr + 2 * (Λ * G) * M =
            Xr * ((1 + A + η) + 2 * (Λ * (CK * r ^ (1 - 2 / p)) * M)) := by
          rw [hGdef]; ring
        rw [e]
        have h3 := mul_le_mul_of_nonneg_right hfin
          (by positivity : 0 ≤ (1 + A + η) + 2 * (Λ * (CK * r ^ (1 - 2 / p)) * M))
        nlinarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) (CF CK : ℝ) (hCF : 0 ≤ CF)
    (hCK : 0 ≤ CK) (L : Submodule ℝ E) (J₀ : E →L[ℝ] E)
    (hF : ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal CF * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}))
    (hK : ∀ (c ρ : ℝ), 0 < ρ → ∀ ξ : ℂ → E, ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → tsupport ξ ⊆ ball (c : ℂ) ρ →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      ∀ z : ℂ, 0 ≤ z.im → ‖ξ z‖ₑ ≤ ENNReal.ofReal (CK * ρ ^ (1 - 2 / p)) *
        (eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im})))
    (x₀ r : ℝ) (hr : 0 < r) (u : ℂ → E)
    (hu : ContDiffOn ℝ ∞ u (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}))
    (huL : ∀ x : ℝ, (x : ℂ) ∈ ball (x₀ : ℂ) r → u x ∈ L)
    (Jc : E → E →L[ℝ] E) (O : Set E) (hJc : JHolomorphic.IsAlmostComplexOn Jc O)
    (huO : Set.MapsTo u (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}) O)
    (hhol : JHolomorphic.IsJHolomorphicOn Jc (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}) u)
    (β : ℂ → ℝ) (hβ : ContDiff ℝ ∞ β) (hβs : tsupport β ⊆ ball (x₀ : ℂ) r)
    (hβ1 : ∀ z ∈ ball (x₀ : ℂ) (r / 2), β z = 1) (Bβ : ℝ) (hBβ : ∀ z, ‖fderiv ℝ β z‖ ≤ Bβ)
    (η Λ A M : ℝ) (hη0 : 0 ≤ η) (hΛ0 : 0 ≤ Λ) (hA0 : 0 ≤ A) (hM0 : 0 ≤ M)
    (hη : ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ‖J₀ - Jc (u z)‖ ≤ η)
    (hΛ : ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ‖fderiv ℝ Jc (u z)‖ ≤ Λ)
    (hA : ‖J₀‖ ≤ A)
    (hM : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im})) ≤ ENNReal.ofReal M)
    (hs1 : CF * η ≤ 1 / 4) (hs2 : CF * Λ * (CK * r ^ (1 - 2 / p)) * M ≤ 1 / 4) :
    eLpNorm (fderiv ℝ (fderiv ℝ u)) (ENNReal.ofReal p)
        (volume.restrict (ball (x₀ : ℂ) (r / 2) ∩ {z : ℂ | 0 < z.im})) ≤
      ENNReal.ofReal (4 * (CF * (Bβ * (1 + A + η) * M)) *
        (1 + A + η + Λ * (CK * r ^ (1 - 2 / p)) * M)) :=
  eLpNorm_fderiv_fderiv_halfBall_le_aux p hp CF CK hCF hCK L J₀ hF hK x₀ r hr u hu huL Jc O hJc huO hhol β hβ hβs hβ1 Bβ hBβ η Λ A M hη0 hΛ0 hA0 hM0 hη hΛ hA hM hs1 hs2
