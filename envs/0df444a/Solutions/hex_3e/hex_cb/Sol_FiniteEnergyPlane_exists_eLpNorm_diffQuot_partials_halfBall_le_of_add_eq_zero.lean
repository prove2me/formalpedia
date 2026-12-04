-- Prove2me | solution 1 for FiniteEnergyPlane.exists_eLpNorm_diffQuot_partials_halfBall_le_of_add_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T10:35:49.141304+00:00
-- url     : https://prove2.me/submissions/cd9e01ff-3f07-41e7-ae10-48c8a54dc9cd

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_aa.hex_cc.Thm_FiniteEnergyPlane_eLpNorm_diffQuot_halfBall_le_of_contDiffOn
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Group.Integral



namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

theorem exists_eLpNorm_diffQuot_partials_halfBall_le_of_add_eq_zero_glue {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (L : Submodule ℝ E) (x₀ R₀ r : ℝ) (hr : 0 < r) (h3r : 3 * r ≤ R₀)
    (u : ℂ → E) (hc : ContinuousOn u (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im}))
    (hs : ContDiffOn ℝ 1 u (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im}))
    (hhol : ∀ z ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im},
      fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z Complex.I) = 0)
    (hbdry : ∀ x : ℝ, (x : ℂ) ∈ ball (x₀ : ℂ) R₀ → u x ∈ L)
    (hLp : MemLp (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im})))
    (J₀ : E →L[ℝ] E) (Cf CM Λ ε A : ℝ) (hΛ : 0 ≤ Λ) (hε : 0 ≤ ε)
    (hCf : ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal Cf * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}))
    (hCM : ∀ ξ : ℂ → E, ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → tsupport ξ ⊆ ball (x₀ : ℂ) (2 * r) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      ∀ z : ℂ, 0 ≤ z.im → ‖ξ z‖ₑ ≤ ENNReal.ofReal CM *
        (eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im})))
    (hJε : ∀ z ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im}, ‖J (u z) - J₀‖ ≤ ε)
    (hJΛ : ∀ z ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im},
      ∀ z' ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im}, ‖J (u z) - J (u z')‖ ≤ Λ * ‖u z - u z'‖)
    (hA : eLpNorm (fun z => fderiv ℝ u z Complex.I) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im})) ≤ ENNReal.ofReal A)
    (hsm1 : Cf * ε ≤ 1 / 4) (hsm2 : Cf * Λ * CM * A ≤ 1 / 4) :
    ∃ C : ℝ, ∀ h : ℝ, h ≠ 0 → |h| < r →
      eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) 1 - fderiv ℝ u z 1)) (ENNReal.ofReal p)
          (volume.restrict (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im})) +
        eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) Complex.I - fderiv ℝ u z Complex.I))
          (ENNReal.ofReal p) (volume.restrict (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im})) ≤
        ENNReal.ofReal C := by
  set P := ENNReal.ofReal p with hPdef
  have hp1 : (1 : ℝ≥0∞) ≤ P := by
    rw [hPdef, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set c₀ : ℂ := (x₀ : ℂ) with hc₀
  set H : Set ℂ := {z : ℂ | 0 < z.im} with hH
  set Hc : Set ℂ := {z : ℂ | 0 ≤ z.im} with hHc
  set V := ball c₀ R₀ ∩ H with hV
  set Bp := ball c₀ R₀ ∩ Hc with hBp
  set B := ball c₀ (2 * r) ∩ H with hB
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHm : MeasurableSet H := hHo.measurableSet
  have hVo : IsOpen V := isOpen_ball.inter hHo
  have hVm : MeasurableSet V := hVo.measurableSet
  have hBo : IsOpen B := isOpen_ball.inter hHo
  have hBm : MeasurableSet B := hBo.measurableSet
  have hVBp : V ⊆ Bp := fun z hz => ⟨hz.1, (show 0 < z.im from hz.2).le⟩
  -- measurability of applied derivatives
  have hfdm : ∀ (f : ℂ → E) (v : ℂ), AEStronglyMeasurable (fun z => fderiv ℝ f z v)
      (volume.restrict H) := by
    intro f v
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    exact (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
  -- the partials of `u` on `V`
  have hap : ∀ v : ℂ, ‖v‖ = 1 → MemLp (fun z => fderiv ℝ u z v) P (volume.restrict V) := by
    intro v hv
    refine hLp.of_le ?_ (ae_of_all _ fun z => ?_)
    · exact (ContinuousLinearMap.apply ℝ E v).continuous.comp_aestronglyMeasurable hLp.1
    · simpa [hv] using (fderiv ℝ u z).le_opNorm v
  have hus : MemLp (fun z => fderiv ℝ u z 1) P (volume.restrict V) := hap 1 (by simp)
  have hut : MemLp (fun z => fderiv ℝ u z Complex.I) P (volume.restrict V) :=
    hap Complex.I (by simp)
  -- constants
  set Cf' := max Cf 0 with hCf'
  set CM' := max CM 0 with hCM'
  have hCf0 : 0 ≤ Cf' := le_max_right _ _
  have hCM0 : 0 ≤ CM' := le_max_right _ _
  set NG := eLpNorm (fun z => fderiv ℝ u z 1) P (volume.restrict V) with hNG
  set NT := eLpNorm (fun z => fderiv ℝ u z Complex.I) P (volume.restrict V) with hNT
  have hNGf : NG ≠ ⊤ := hus.2.ne
  have hNTf : NT ≠ ⊤ := hut.2.ne
  have hsm1' : Cf' * ε ≤ 1 / 4 := by
    rcases le_or_gt 0 Cf with h1 | h1
    · rw [hCf', max_eq_left h1]; exact hsm1
    · rw [hCf', max_eq_right h1.le]; norm_num
  have hsm2' : Cf' * Λ * CM' * NT.toReal ≤ 1 / 4 := by
    have hNTA : NT.toReal ≤ max A 0 := by
      rcases le_or_gt 0 A with h3 | h3
      · rw [max_eq_left h3]; exact ENNReal.toReal_le_of_le_ofReal h3 hA
      · rw [max_eq_right h3.le]
        have : NT = 0 := le_antisymm (hA.trans (by rw [ENNReal.ofReal_of_nonpos h3.le])) bot_le
        rw [this, ENNReal.toReal_zero]
    have e1 : Cf' * Λ * CM' * NT.toReal ≤ Cf' * Λ * CM' * max A 0 :=
      mul_le_mul_of_nonneg_left hNTA (by positivity)
    refine e1.trans ?_
    rcases le_or_gt 0 Cf with h1 | h1
    · rcases le_or_gt 0 CM with h2 | h2
      · rcases le_or_gt 0 A with h3 | h3
        · rw [hCf', hCM', max_eq_left h1, max_eq_left h2, max_eq_left h3]; exact hsm2
        · rw [max_eq_right h3.le]; norm_num
      · rw [hCM', max_eq_right h2.le]; norm_num
    · rw [hCf', max_eq_right h1.le]; norm_num
  have hCf2 : ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ Hc →
      ContDiffOn ℝ 1 ξ H → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) P (volume.restrict H) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) P (volume.restrict H) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) P (volume.restrict H) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) P (volume.restrict H) ≤
        ENNReal.ofReal Cf' * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          P (volume.restrict H) := by
    intro ξ h1 h2 h3 h4 h5 h6
    refine (hCf ξ h1 h2 h3 h4 h5 h6).trans ?_
    gcongr; exact le_max_left _ _
  -- the cutoff
  let bump : ContDiffBump c₀ := ⟨r, 3 * r / 2, hr, by linarith⟩
  set β : ℂ → ℝ := fun z => bump z with hβdef
  have hβ : ContDiff ℝ ∞ β := bump.contDiff
  obtain ⟨M, hM⟩ := (hβ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (bump.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c₀)
  have hβs : tsupport β ⊆ closedBall c₀ (3 * r / 2) := bump.tsupport_eq.le
  have hβB : tsupport β ⊆ ball c₀ (2 * r) := hβs.trans (closedBall_subset_ball (by linarith))
  have hβ1 : ∀ z ∈ ball c₀ r, β z = 1 := fun z hz =>
    bump.one_of_mem_closedBall (ball_subset_closedBall hz)
  have hβb : ∀ z, ‖β z‖ ≤ 1 := fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg bump.nonneg]; exact bump.le_one
  have hβd : ∀ z, HasFDerivAt β (fderiv ℝ β z) z := fun z =>
    ((hβ.differentiable (by simp)) z).hasFDerivAt
  have hbM : ∀ (v : ℂ), ‖v‖ = 1 → ∀ z, ‖fderiv ℝ β z v‖ ≤ M := fun v hv z =>
    ((fderiv ℝ β z).le_opNorm v).trans (by rw [hv, mul_one]; exact hM z)
  have hβ0 : ∀ z, z ∉ tsupport β → β =ᶠ[𝓝 z] 0 := fun z hz =>
    notMem_tsupport_iff_eventuallyEq.1 hz
  set K1 := M * (1 + ‖J₀‖ + ε) with hK1_def
  have hK10 : 0 ≤ K1 := mul_nonneg hM0 (by positivity)
  refine ⟨2 * (Cf' * K1 * NG.toReal), fun h hh0 hhr => ?_⟩
  -- the shift
  set a : ℂ := (h : ℂ) with ha_def
  have ha : ‖a‖ = |h| := by rw [ha_def, Complex.norm_real, Real.norm_eq_abs]
  have ha_im : ∀ z : ℂ, (z + a).im = z.im := fun z => by simp [ha_def]
  have hshift : ∀ z ∈ ball c₀ (2 * r), z + a ∈ ball c₀ R₀ := by
    intro z hz
    have h1 := mem_ball.1 hz
    have h2 : dist (z + a) z ≤ |h| := by rw [dist_eq_norm, add_sub_cancel_left, ha]
    rw [mem_ball]; linarith [dist_triangle (z + a) z c₀]
  have hball : ∀ z ∈ ball c₀ (2 * r), z ∈ ball c₀ R₀ := fun z hz =>
    ball_subset_ball (by linarith) hz
  have hBV : B ⊆ V := fun z hz => ⟨hball z hz.1, hz.2⟩
  have hBaV : ∀ z ∈ B, z + a ∈ V := fun z hz =>
    ⟨hshift z hz.1, by simp only [hH, mem_setOf_eq, ha_im]; exact hz.2⟩
  have hBH : B ⊆ H := inter_subset_right
  -- the difference quotients
  set w : ℂ → E := fun z => h⁻¹ • (u (z + a) - u z) with hw_def
  set ξ : ℂ → E := fun z => β z • w z with hξ_def
  have hU : ∀ z ∈ V, HasFDerivAt u (fderiv ℝ u z) z := fun z hz =>
    ((hs.differentiableOn one_ne_zero z hz).differentiableAt (hVo.mem_nhds hz)).hasFDerivAt
  have hwd : ∀ z ∈ B, HasFDerivAt w (h⁻¹ • (fderiv ℝ u (z + a) - fderiv ℝ u z)) z := by
    intro z hz
    have h1 : HasFDerivAt (fun y => u (y + a)) (fderiv ℝ u (z + a)) z := by
      have := (hU (z + a) (hBaV z hz)).comp z ((hasFDerivAt_id z).add_const a)
      simpa [Function.comp_def] using this
    exact (h1.sub (hU z (hBV hz))).const_smul h⁻¹
  have hξd : ∀ z ∈ B, ∀ v : ℂ, fderiv ℝ ξ z v =
      fderiv ℝ β z v • w z + β z • (h⁻¹ • (fderiv ℝ u (z + a) v - fderiv ℝ u z v)) := by
    intro z hz v
    have hX : HasFDerivAt ξ _ z := (hβd z).smul (hwd z hz)
    rw [hX.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply]
    abel
  have hξ0 : ∀ z, z ∉ tsupport β → ξ =ᶠ[𝓝 z] 0 := fun z hz => by
    filter_upwards [hβ0 z hz] with y hy
    simp [hξ_def, hy]
  have hξd0 : ∀ z, z ∉ tsupport β → fderiv ℝ ξ z = 0 := fun z hz => by
    rw [(hξ0 z hz).fderiv_eq]; exact fderiv_const_apply _
  have hξts : tsupport ξ ⊆ tsupport β := tsupport_smul_subset_left _ _
  -- regularity of `ξ`
  have hξcd : ContDiffOn ℝ 1 ξ H := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hzB : z ∈ ball c₀ (2 * r)
    · have hzB' : z ∈ B := ⟨hzB, hz⟩
      have hu1 : ContDiffAt ℝ 1 u z := hs.contDiffAt (hVo.mem_nhds (hBV hzB'))
      have hu2 : ContDiffAt ℝ 1 u (z + a) := hs.contDiffAt (hVo.mem_nhds (hBaV z hzB'))
      have hu2' : ContDiffAt ℝ 1 (fun y => u (y + a)) z :=
        hu2.comp z (contDiffAt_id.add contDiffAt_const)
      exact (hβ.contDiffAt.of_le (by exact_mod_cast le_top)).smul
        ((hu2'.sub hu1).const_smul h⁻¹)
    · have : z ∉ tsupport β := fun h' => hzB (hβB h')
      exact contDiffAt_const.congr_of_eventuallyEq (hξ0 z this)
  have hξc : ContinuousOn ξ Hc := by
    intro z hz
    by_cases hzB : z ∈ ball c₀ (2 * r)
    · have hwc : ContinuousOn w (ball c₀ (2 * r) ∩ Hc) := by
        have h1 : ContinuousOn (fun y => u (y + a)) (ball c₀ (2 * r) ∩ Hc) :=
          hc.comp (continuous_add_right a).continuousOn (fun y hy =>
            ⟨hshift y hy.1, by simp only [hHc, mem_setOf_eq, ha_im]; exact hy.2⟩)
        exact (h1.sub (hc.mono fun y hy => ⟨hball y hy.1, hy.2⟩)).const_smul h⁻¹
      have hξc' : ContinuousOn ξ (ball c₀ (2 * r) ∩ Hc) :=
        hβ.continuous.continuousOn.smul hwc
      refine (hξc' z ⟨hzB, hz⟩).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.2 ⟨ball c₀ (2 * r), isOpen_ball, hzB, fun y hy => ⟨hy.1, hy.2⟩⟩
    · have : z ∉ tsupport β := fun h' => hzB (hβB h')
      exact (continuousAt_const.congr (hξ0 z this).symm).continuousWithinAt
  have hξK : HasCompactSupport ξ :=
    (isCompact_closedBall c₀ (3 * r / 2)).of_isClosed_subset (isClosed_tsupport _)
      (hξts.trans hβs)
  have hξL : ∀ x : ℝ, ξ x ∈ L := by
    intro x
    by_cases hx : (x : ℂ) ∈ ball c₀ (2 * r)
    · have h1 : u x ∈ L := hbdry x (hball _ hx)
      have h2 : u ((x : ℂ) + a) ∈ L := by
        have e : (x : ℂ) + a = ((x + h : ℝ) : ℂ) := by rw [ha_def]; push_cast; ring
        rw [e]; exact hbdry _ (e ▸ hshift _ hx)
      exact L.smul_mem _ (L.smul_mem _ (L.sub_mem h2 h1))
    · have : (x : ℂ) ∉ tsupport β := fun h' => hx (hβB h')
      have h0 : β x = 0 := image_eq_zero_of_notMem_tsupport this
      simp [hξ_def, h0]
  -- integrability on `B`
  have tr : ∀ {g : ℂ → E}, MemLp g P (volume.restrict V) →
      MemLp (fun z => g (z + a)) P (volume.restrict B) ∧
        eLpNorm (fun z => g (z + a)) P (volume.restrict B) ≤ eLpNorm g P (volume.restrict V) := by
    intro g hg
    have hmp := (measurePreserving_add_right (volume : Measure ℂ) a).restrict_preimage hVm
    have hBa : volume.restrict B ≤ volume.restrict ((· + a) ⁻¹' V) :=
      Measure.restrict_mono (fun z hz => hBaV z hz) le_rfl
    exact ⟨(hg.comp_measurePreserving hmp).mono_measure hBa,
      (eLpNorm_mono_measure _ hBa).trans (eLpNorm_comp_measurePreserving hg.1 hmp).le⟩
  have hμBV : volume.restrict B ≤ volume.restrict V := Measure.restrict_mono hBV le_rfl
  have hwG : eLpNorm w P (volume.restrict B) ≤ NG := by
    have hsub : ball c₀ (2 * r + |h|) ∩ H ⊆ V := fun z hz =>
      ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
    refine (eLpNorm_diffQuot_halfBall_le_of_contDiffOn P hp1 u c₀ (2 * r) h hh0
      (hs.mono hsub)).trans ?_
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
  have mw : MemLp w P (volume.restrict B) := by
    refine ⟨?_, hwG.trans_lt hNGf.lt_top⟩
    have hwc : ContinuousOn w B := by
      have h1 : ContinuousOn (fun y => u (y + a)) B :=
        hc.comp (continuous_add_right a).continuousOn (fun y hy => hVBp (hBaV y hy))
      exact (h1.sub (hc.mono fun y hy => hVBp (hBV hy))).const_smul h⁻¹
    exact hwc.aestronglyMeasurable hBm
  set ws : ℂ → E := fun z => h⁻¹ • (fderiv ℝ u (z + a) 1 - fderiv ℝ u z 1) with hws_def
  set wt : ℂ → E := fun z => h⁻¹ • (fderiv ℝ u (z + a) Complex.I - fderiv ℝ u z Complex.I)
    with hwt_def
  have mws : MemLp ws P (volume.restrict B) :=
    ((tr hus).1.sub (hus.mono_measure hμBV)).const_smul h⁻¹
  have mwt : MemLp wt P (volume.restrict B) :=
    ((tr hut).1.sub (hut.mono_measure hμBV)).const_smul h⁻¹
  set ξs : ℂ → E := fun z => fderiv ℝ ξ z 1 with hξs_def
  set ξt : ℂ → E := fun z => fderiv ℝ ξ z Complex.I with hξt_def
  have hξsB : ∀ z ∈ B, ξs z = fderiv ℝ β z 1 • w z + β z • ws z := fun z hz => hξd z hz 1
  have hξtB : ∀ z ∈ B, ξt z = fderiv ℝ β z Complex.I • w z + β z • wt z := fun z hz =>
    hξd z hz Complex.I
  have hbsc : Continuous fun z => fderiv ℝ β z 1 :=
    (hβ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hbtc : Continuous fun z => fderiv ℝ β z Complex.I :=
    (hβ.continuous_fderiv (by simp)).clm_apply continuous_const
  have mξsB : MemLp ξs P (volume.restrict B) := by
    refine MemLp.ae_eq (ae_restrict_of_forall_mem hBm fun z hz => (hξsB z hz).symm) ?_
    refine (mw.of_le_mul (c := M) (hbsc.aestronglyMeasurable.smul mw.1)
      (ae_of_all _ fun z => ?_)).add (mws.of_le_mul (c := 1)
      (hβ.continuous.aestronglyMeasurable.smul mws.1) (ae_of_all _ fun z => ?_))
    · exact (norm_smul _ _).le.trans
        (mul_le_mul_of_nonneg_right (hbM 1 (by simp) z) (norm_nonneg _))
    · exact (norm_smul _ _).le.trans (mul_le_mul_of_nonneg_right (hβb z) (norm_nonneg _))
  have mξtB : MemLp ξt P (volume.restrict B) := by
    refine MemLp.ae_eq (ae_restrict_of_forall_mem hBm fun z hz => (hξtB z hz).symm) ?_
    refine (mw.of_le_mul (c := M) (hbtc.aestronglyMeasurable.smul mw.1)
      (ae_of_all _ fun z => ?_)).add (mwt.of_le_mul (c := 1)
      (hβ.continuous.aestronglyMeasurable.smul mwt.1) (ae_of_all _ fun z => ?_))
    · exact (norm_smul _ _).le.trans
        (mul_le_mul_of_nonneg_right (hbM Complex.I (by simp) z) (norm_nonneg _))
    · exact (norm_smul _ _).le.trans (mul_le_mul_of_nonneg_right (hβb z) (norm_nonneg _))
  -- from `B` to `H` by support
  have hres : ∀ {g : ℂ → E}, g.support ⊆ ball c₀ (2 * r) →
      eLpNorm g P (volume.restrict B) = eLpNorm g P (volume.restrict H) := by
    intro g hg
    rw [← eLpNorm_restrict_eq_of_support_subset (μ := volume.restrict H) hg,
      Measure.restrict_restrict measurableSet_ball]
  have hsuppd : ∀ v : ℂ, (fun z => fderiv ℝ ξ z v).support ⊆ ball c₀ (2 * r) := by
    intro v z hz
    by_contra hzB
    exact hz (by simp [hξd0 z fun h' => hzB (hβB h')])
  have hsuppE : (fun z => ξs z + J₀ (ξt z)).support ⊆ ball c₀ (2 * r) := by
    intro z hz
    by_contra hzB
    exact hz (by simp [hξs_def, hξt_def, hξd0 z fun h' => hzB (hβB h')])
  have mξs : MemLp ξs P (volume.restrict H) :=
    ⟨hfdm ξ 1, by rw [← hres (hsuppd 1)]; exact mξsB.2⟩
  have mξt : MemLp ξt P (volume.restrict H) :=
    ⟨hfdm ξ Complex.I, by rw [← hres (hsuppd Complex.I)]; exact mξtB.2⟩
  have hF := hCf2 ξ hξK hξc hξcd hξL mξs mξt
  have hMo := hCM ξ hξc hξcd (hξts.trans hβB) mξs mξt
  set X := eLpNorm ξs P (volume.restrict H) + eLpNorm ξt P (volume.restrict H) with hX_def
  have hXfin : X ≠ ⊤ := ENNReal.add_ne_top.2 ⟨mξs.2.ne, mξt.2.ne⟩
  set k := ENNReal.ofReal CM' * X with hk_def
  have hk : k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXfin
  have hξb : ∀ z ∈ B, ‖ξ z‖ ≤ k.toReal := fun z hz => by
    have := (hMo z (show 0 < z.im from hz.2).le).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left CM 0)) bot_le)
    rw [← ofReal_norm_eq_enorm] at this
    exact (ENNReal.ofReal_le_iff_le_toReal hk).1 this
  -- the pointwise estimate on `B`
  have hpt : ∀ z ∈ B, ‖ξs z + J₀ (ξt z)‖ ≤
      K1 * ‖w z‖ + ε * ‖ξt z‖ + (Λ * k.toReal) * ‖fderiv ℝ u (z + a) Complex.I‖ := by
    intro z hz
    have hzV := hBV hz
    have hzaV := hBaV z hz
    have hzS : z ∈ Bp := hVBp hzV
    have hzaS : z + a ∈ Bp := hVBp hzaV
    have hus1 : fderiv ℝ u z 1 = -J (u z) (fderiv ℝ u z Complex.I) :=
      eq_neg_of_add_eq_zero_left (hhol z hzV)
    have hus2 : fderiv ℝ u (z + a) 1 = -J (u (z + a)) (fderiv ℝ u (z + a) Complex.I) :=
      eq_neg_of_add_eq_zero_left (hhol (z + a) hzaV)
    set bs := fderiv ℝ β z 1
    set bt := fderiv ℝ β z Complex.I
    set ut' := fderiv ℝ u (z + a) Complex.I
    have hid : ξs z + J₀ (ξt z) = bs • w z + bt • J₀ (w z) +
        (J₀ - J (u z)) (β z • wt z) +
        (β z * h⁻¹) • (J (u z) - J (u (z + a))) ut' := by
      rw [hξsB z hz, hξtB z hz]
      simp only [hws_def, hwt_def, hus1, hus2, map_add, map_smul, map_sub,
        ContinuousLinearMap.sub_apply, smul_sub, smul_add, mul_smul, smul_neg, neg_sub]
      module
    have hwn : ‖u z - u (z + a)‖ = |h| * ‖w z‖ := by
      rw [hw_def]; simp only [norm_smul, norm_inv, Real.norm_eq_abs]
      rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 hh0), one_mul, norm_sub_rev]
    have hbs : ‖bs‖ ≤ M := hbM 1 (by simp) z
    have hbt : ‖bt‖ ≤ M := hbM Complex.I (by simp) z
    have t1 : ‖bs • w z‖ ≤ M * ‖w z‖ := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right hbs (norm_nonneg _)
    have t2 : ‖bt • J₀ (w z)‖ ≤ M * ‖J₀‖ * ‖w z‖ := by
      rw [norm_smul, mul_assoc]
      exact mul_le_mul hbt (J₀.le_opNorm _) (norm_nonneg _) hM0
    have hβwt : β z • wt z = ξt z - bt • w z := by rw [hξtB z hz]; abel
    have t3 : ‖(J₀ - J (u z)) (β z • wt z)‖ ≤ ε * ‖ξt z‖ + ε * M * ‖w z‖ := by
      have hn : ‖J₀ - J (u z)‖ ≤ ε := by rw [norm_sub_rev]; exact hJε z hzS
      calc ‖(J₀ - J (u z)) (β z • wt z)‖ ≤ ‖J₀ - J (u z)‖ * ‖β z • wt z‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ε * (‖ξt z‖ + M * ‖w z‖) := by
            refine mul_le_mul hn ?_ (norm_nonneg _) hε
            rw [hβwt]
            refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_smul]; exact mul_le_mul_of_nonneg_right hbt (norm_nonneg _)
        _ = ε * ‖ξt z‖ + ε * M * ‖w z‖ := by ring
    have t4 : ‖(β z * h⁻¹) • (J (u z) - J (u (z + a))) ut'‖ ≤ Λ * k.toReal * ‖ut'‖ := by
      have hJ := hJΛ z hzS (z + a) hzaS
      have hξz : ‖β z‖ * ‖w z‖ ≤ k.toReal := by
        have := hξb z hz; rwa [hξ_def, norm_smul] at this
      calc ‖(β z * h⁻¹) • (J (u z) - J (u (z + a))) ut'‖
          ≤ ‖β z * h⁻¹‖ * (‖J (u z) - J (u (z + a))‖ * ‖ut'‖) := by
            rw [norm_smul]; gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖β z * h⁻¹‖ * ((Λ * (|h| * ‖w z‖)) * ‖ut'‖) := by
            gcongr; rw [← hwn]; exact hJ
        _ = Λ * (‖β z‖ * ‖w z‖) * ‖ut'‖ := by
            simp only [norm_mul, norm_inv, Real.norm_eq_abs]
            field_simp
        _ ≤ Λ * k.toReal * ‖ut'‖ := by gcongr
    rw [hid]
    calc ‖bs • w z + bt • J₀ (w z) + (J₀ - J (u z)) (β z • wt z) +
          (β z * h⁻¹) • (J (u z) - J (u (z + a))) ut'‖
        ≤ ‖bs • w z‖ + ‖bt • J₀ (w z)‖ + ‖(J₀ - J (u z)) (β z • wt z)‖ +
          ‖(β z * h⁻¹) • (J (u z) - J (u (z + a))) ut'‖ := norm_add₄_le
      _ ≤ M * ‖w z‖ + M * ‖J₀‖ * ‖w z‖ + (ε * ‖ξt z‖ + ε * M * ‖w z‖) +
          Λ * k.toReal * ‖ut'‖ := by gcongr
      _ = K1 * ‖w z‖ + ε * ‖ξt z‖ + (Λ * k.toReal) * ‖ut'‖ := by
          rw [hK1_def]; ring
  -- `L^p` norms
  have hnorm : ∀ (c : ℝ) {g : ℂ → E}, 0 ≤ c →
      eLpNorm (fun z => c * ‖g z‖) P (volume.restrict B) ≤
        ENNReal.ofReal c * eLpNorm g P (volume.restrict B) := fun c g hc =>
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (norm_nonneg _))]) P
  have hLk0 : 0 ≤ Λ * k.toReal := mul_nonneg hΛ ENNReal.toReal_nonneg
  have n2 := (tr hut).1
  have hsum : eLpNorm (fun z => ξs z + J₀ (ξt z)) P (volume.restrict B) ≤
      ENNReal.ofReal K1 * eLpNorm w P (volume.restrict B) +
        ENNReal.ofReal ε * eLpNorm ξt P (volume.restrict B) +
        ENNReal.ofReal (Λ * k.toReal) *
          eLpNorm (fun z => fderiv ℝ u (z + a) Complex.I) P (volume.restrict B) := by
    refine (eLpNorm_mono_ae_real (ae_restrict_of_forall_mem hBm hpt)).trans ?_
    have a1 := mw.1.norm.const_mul K1
    have a2 := mξtB.1.norm.const_mul ε
    have a3 := n2.1.norm.const_mul (Λ * k.toReal)
    refine (eLpNorm_add_le (a1.add a2) a3 hp1).trans ?_
    refine add_le_add ((eLpNorm_add_le a1 a2 hp1).trans (add_le_add ?_ ?_)) ?_
    · exact hnorm K1 hK10
    · exact hnorm ε hε
    · exact hnorm (Λ * k.toReal) hLk0
  have hξtBH : eLpNorm ξt P (volume.restrict B) ≤ eLpNorm ξt P (volume.restrict H) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hBH le_rfl)
  have hmain : X ≤ ENNReal.ofReal Cf' * (ENNReal.ofReal K1 * NG + ENNReal.ofReal ε * X +
      ENNReal.ofReal Λ * (ENNReal.ofReal CM' * X) * NT) := by
    refine hF.trans ?_
    rw [← hres hsuppE]
    gcongr
    refine hsum.trans ?_
    rw [ENNReal.ofReal_mul hΛ, ENNReal.ofReal_toReal hk]
    gcongr
    · exact hξtBH.trans le_add_self
    · exact (tr hut).2
  have hXr : X.toReal ≤ Cf' * (K1 * NG.toReal + ε * X.toReal +
      Λ * (CM' * X.toReal) * NT.toReal) := by
    have := (ENNReal.toReal_le_toReal hXfin (by finiteness)).2 hmain
    generalize X = Y at this hXfin ⊢
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)] at this
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCf0, ENNReal.toReal_ofReal hK10,
      ENNReal.toReal_ofReal hε, ENNReal.toReal_ofReal hΛ, ENNReal.toReal_ofReal hCM0] using this
  have hx0 : 0 ≤ X.toReal := ENNReal.toReal_nonneg
  have hXbound : X.toReal ≤ 2 * (Cf' * K1 * NG.toReal) := by
    have e1 : Cf' * (ε * X.toReal) ≤ 1 / 4 * X.toReal := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsm1' hx0
    have e2 : Cf' * (Λ * (CM' * X.toReal) * NT.toReal) ≤ 1 / 4 * X.toReal := by
      have : Cf' * (Λ * (CM' * X.toReal) * NT.toReal) = Cf' * Λ * CM' * NT.toReal * X.toReal := by
        ring
      rw [this]; exact mul_le_mul_of_nonneg_right hsm2' hx0
    nlinarith
  -- back to the difference quotients on `B(x₀, r) ∩ H`
  have hrH : ball c₀ r ∩ H ⊆ H := inter_subset_right
  have hμr : volume.restrict (ball c₀ r ∩ H) ≤ volume.restrict H :=
    Measure.restrict_mono hrH le_rfl
  have hrm : MeasurableSet (ball c₀ r ∩ H) := measurableSet_ball.inter hHm
  have hd0 : ∀ z ∈ ball c₀ r, fderiv ℝ β z = 0 := by
    intro z hz
    have : β =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun y hy => hβ1 y hy
    rw [this.fderiv_eq]; exact fderiv_const_apply _
  have hrB : ∀ z ∈ ball c₀ r ∩ H, z ∈ B := fun z hz =>
    ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  have e1 : eLpNorm ws P (volume.restrict (ball c₀ r ∩ H)) ≤ eLpNorm ξs P (volume.restrict H) := by
    refine le_of_eq_of_le (eLpNorm_congr_ae (ae_restrict_of_forall_mem hrm
      fun z hz => ?_)) (eLpNorm_mono_measure _ hμr)
    rw [hξsB z (hrB z hz), hd0 z hz.1, hβ1 z hz.1]; simp
  have e2 : eLpNorm wt P (volume.restrict (ball c₀ r ∩ H)) ≤ eLpNorm ξt P (volume.restrict H) := by
    refine le_of_eq_of_le (eLpNorm_congr_ae (ae_restrict_of_forall_mem hrm
      fun z hz => ?_)) (eLpNorm_mono_measure _ hμr)
    rw [hξtB z (hrB z hz), hd0 z hz.1, hβ1 z hz.1]; simp
  calc eLpNorm ws P (volume.restrict (ball c₀ r ∩ H)) +
        eLpNorm wt P (volume.restrict (ball c₀ r ∩ H))
      ≤ X := add_le_add e1 e2
    _ = ENNReal.ofReal X.toReal := (ENNReal.ofReal_toReal hXfin).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hXbound

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff

theorem solution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (L : Submodule ℝ E) (x₀ R₀ r : ℝ) (hr : 0 < r) (h3r : 3 * r ≤ R₀)
    (u : ℂ → E) (hc : ContinuousOn u (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im}))
    (hs : ContDiffOn ℝ 1 u (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im}))
    (hhol : ∀ z ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im},
      fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z Complex.I) = 0)
    (hbdry : ∀ x : ℝ, (x : ℂ) ∈ ball (x₀ : ℂ) R₀ → u x ∈ L)
    (hLp : MemLp (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im})))
    (J₀ : E →L[ℝ] E) (Cf CM Λ ε A : ℝ) (hΛ : 0 ≤ Λ) (hε : 0 ≤ ε)
    (hCf : ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal Cf * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}))
    (hCM : ∀ ξ : ℂ → E, ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → tsupport ξ ⊆ ball (x₀ : ℂ) (2 * r) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      ∀ z : ℂ, 0 ≤ z.im → ‖ξ z‖ₑ ≤ ENNReal.ofReal CM *
        (eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im})))
    (hJε : ∀ z ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im}, ‖J (u z) - J₀‖ ≤ ε)
    (hJΛ : ∀ z ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im},
      ∀ z' ∈ ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 ≤ z.im}, ‖J (u z) - J (u z')‖ ≤ Λ * ‖u z - u z'‖)
    (hA : eLpNorm (fun z => fderiv ℝ u z Complex.I) (ENNReal.ofReal p)
      (volume.restrict (ball (x₀ : ℂ) R₀ ∩ {z : ℂ | 0 < z.im})) ≤ ENNReal.ofReal A)
    (hsm1 : Cf * ε ≤ 1 / 4) (hsm2 : Cf * Λ * CM * A ≤ 1 / 4) :
    ∃ C : ℝ, ∀ h : ℝ, h ≠ 0 → |h| < r →
      eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) 1 - fderiv ℝ u z 1)) (ENNReal.ofReal p)
          (volume.restrict (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im})) +
        eLpNorm (fun z => h⁻¹ • (fderiv ℝ u (z + h) Complex.I - fderiv ℝ u z Complex.I))
          (ENNReal.ofReal p) (volume.restrict (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im})) ≤
        ENNReal.ofReal C :=
  FiniteEnergyPlane.exists_eLpNorm_diffQuot_partials_halfBall_le_of_add_eq_zero_glue p hp J L x₀ R₀ r hr h3r u hc hs hhol hbdry hLp J₀ Cf CM Λ ε A hΛ hε hCf hCM hJε hJΛ hA hsm1 hsm2
