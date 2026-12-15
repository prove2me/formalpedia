-- Prove2me | solution 1 for HaarConvolution.haarConv_ae_eq_integral_smul_compMeasurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T13:12:58.686779+00:00
-- url     : https://prove2.me/submissions/158b7a1c-b0ef-4b38-9e64-b5f03e8f6fb4

/-
The proof through haarAverage_ae below reproduces lines 1–340 of
bhiaibogf's accepted proof of ApproxIdentity.eLpNorm_haarConv_sub_lt,
Prove2Me submission 35d75e4b-6eb5-42f4-8b84-a614094155c7 for
6f3c47f4-dc72-4da2-a6d5-c5cd994f9f6c. It includes the author's
Mathlib adaptation for compact approximation. The separate convolution
statement and the earlier reduction are due to emmgaml.
-/
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory MeasureTheory.Measure Topology Filter Set Function
open scoped ENNReal NNReal Pointwise

set_option autoImplicit false

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- On each compact set the inverted Haar measure is bounded by a multiple of Haar measure. -/
private lemma inv_restrict_le_smul_restrict {K : Set G} (hK : IsCompact K) :
    ∃ c : ℝ≥0, μ.inv.restrict K ≤ c • μ.restrict K := by
  obtain ⟨g, hgK, hgS, hg01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  have hgC : HasCompactSupport g := hgS
  obtain ⟨a, haC, ha0, ha1⟩ := exists_continuous_nonneg_pos (1 : G)
  let D : G → ℝ := fun x => ∫ y, a (y⁻¹ * x) ∂μ.inv
  have hD : Continuous D := continuous_integral_apply_inv_mul a.continuous haC
  have hD0 (x : G) : 0 < D x := by
    have hcont : Continuous (fun y : G => a (y⁻¹ * x)) := by fun_prop
    apply (integral_pos_iff_support_of_nonneg _ _).2
    · exact hcont.isOpen_support.measure_pos μ.inv ⟨x, by simpa using ha1⟩
    · exact fun y => ha0 (y⁻¹ * x)
    · exact hcont.integrable_of_hasCompactSupport
        (haC.comp_homeomorph ((Homeomorph.inv G).trans (Homeomorph.mulRight x)))
  let A : ℝ := ∫ x, a x ∂μ
  have hA : 0 < A := a.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero haC ha0 ha1
  have hdens (f : G → ℝ) (hf : Continuous f) (hfC : HasCompactSupport f) :
      (∫ x, f x ∂μ.inv) = ∫ x, f x * (D x / A) ∂μ := by
    have h := integral_isMulLeftInvariant_isMulRightInvariant_combo (μ := μ) (ν := μ.inv)
      (hf.mul hD) hfC.mul_right a.continuous haC ha0 ha1
    change (∫ x, f x * D x ∂μ) = (∫ x, f x * D x * (D x)⁻¹ ∂μ.inv) * A at h
    simp_rw [mul_assoc, mul_inv_cancel₀ (hD0 _).ne', mul_one] at h
    simp_rw [div_eq_mul_inv, ← mul_assoc, integral_mul_const, h, mul_assoc,
      mul_inv_cancel₀ hA.ne', mul_one]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x, ‖g x * (D x / A)‖ ≤ C :=
    (g.continuous.mul (hD.div_const A)).bounded_above_of_compact_support hgC.mul_right
  let c : ℝ≥0 := ⟨max C 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by
    exact ENNReal.coe_ne_zero.2 (fun h => (lt_of_lt_of_le zero_lt_one (le_max_right C 1)).ne' (congrArg NNReal.toReal h))
  have hcompact (L : Set G) (hL : IsCompact L) (hLK : L ⊆ K) :
      μ.inv L ≤ (c : ℝ≥0∞) * μ L := by
    rw [hL.measure_eq_biInf_integral_hasCompactSupport μ]
    simp only [ENNReal.mul_iInf_of_ne hc0 ENNReal.coe_ne_top, le_iInf_iff]
    intro f hf hfC hfL hf0
    have hfg : Continuous (fun x => f x * g x) := hf.mul g.continuous
    have hfgC : HasCompactSupport (fun x => f x * g x) := hfC.mul_right
    have hfg0 : ∀ x, 0 ≤ f x * g x := fun x => mul_nonneg (hf0 x) (hg01.2 x).1
    calc
      μ.inv L ≤ ENNReal.ofReal (∫ x, f x * g x ∂μ.inv) :=
        (hfg.integrable_of_hasCompactSupport hfgC).measure_le_integral
          (Eventually.of_forall hfg0) (fun x hx => by simp [hfL hx, hgK (hLK hx)])
      _ ≤ (c : ℝ≥0∞) * ENNReal.ofReal (∫ x, f x ∂μ) := by
        rw [hdens _ hfg hfgC, ← ENNReal.ofReal_coe_nnreal (p := c),
          ← ENNReal.ofReal_mul c.coe_nonneg, ← integral_const_mul]
        apply ENNReal.ofReal_le_ofReal
        apply integral_mono
        · exact (hfg.mul (hD.div_const A)).integrable_of_hasCompactSupport hfgC.mul_right
        · exact (continuous_const.mul hf).integrable_of_hasCompactSupport hfC.mul_left
        · intro x
          change f x * g x * (D x / A) ≤ (c : ℝ) * f x
          rw [mul_assoc, mul_comm (c : ℝ)]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hC x).trans (le_max_left _ _))) (hf0 x)
  refine ⟨c, Measure.le_iff.2 fun s hs => ?_⟩
  change μ.inv.restrict K s ≤ (c : ℝ≥0∞) * μ.restrict K s
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  rw [(hs.inter hK.measurableSet).measure_eq_iSup_isCompact_of_ne_top
    ((measure_mono inter_subset_right).trans_lt hK.measure_lt_top).ne (μ := μ.inv)]
  exact iSup_le fun L => iSup_le fun hLs => iSup_le fun hL =>
    (hcompact L hL (hLs.trans inter_subset_right)).trans
      (mul_le_mul_right (measure_mono hLs) _)

end

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (p : ℝ≥0∞) [Fact (1 ≤ p)]

private noncomputable def leftTranslate (y : G) : Lp ℂ p μ →ₗᵢ[ℝ] Lp ℂ p μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : G => y⁻¹ * x) (measurePreserving_mul_left μ y⁻¹)

omit [T2Space G] in
private lemma continuous_leftTranslate (hp : p ≠ ⊤) (F : Lp ℂ p μ) :
    Continuous (fun y => leftTranslate μ p y F) := by
  let g : C(G, C(G, G)) :=
    (ContinuousMap.mk (fun q : G × G => q.1⁻¹ * q.2) (by fun_prop)).curry
  exact Continuous.compMeasurePreservingLp (f := fun _ : G => F) (g := fun y => g y)
    continuous_const g.continuous (fun y => measurePreserving_mul_left μ y⁻¹) hp

omit [LocallyCompactSpace G] [T2Space G] [μ.Regular] in
private lemma leftTranslate_ae (y : G) {f : G → ℂ} (hf : MemLp f p μ) :
    ⇑(leftTranslate μ p y (hf.toLp f)) =ᵐ[μ] (fun x => f (y⁻¹ * x)) :=
  (Lp.coeFn_compMeasurePreserving _ (measurePreserving_mul_left μ y⁻¹)).trans
    ((measurePreserving_mul_left μ y⁻¹).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)

private noncomputable def haarAverage (ψ : G → ℂ) (F : Lp ℂ p μ) : Lp ℂ p μ :=
  ∫ y, ψ y • leftTranslate μ p y F ∂μ

omit [T2Space G] in
private lemma integrable_haarAverage (hp : p ≠ ⊤) {ψ : G → ℂ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (F : Lp ℂ p μ) :
    Integrable (fun y => ψ y • leftTranslate μ p y F) μ :=
  (hψ.smul (continuous_leftTranslate μ p hp F)).integrable_of_hasCompactSupport hψc.smul_right

omit [T2Space G] in
private lemma continuous_haarAverage (hp : p ≠ ⊤) {ψ : G → ℂ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) : Continuous (haarAverage μ p ψ) := by
  apply LipschitzWith.continuous (K := ‖∫ y, ‖ψ y‖ ∂μ‖₊)
  apply LipschitzWith.of_dist_le_mul
  intro F H
  rw [dist_eq_norm, dist_eq_norm]
  have hint := integrable_haarAverage μ p hp hψ hψc
  have hsub : haarAverage μ p ψ F - haarAverage μ p ψ H = haarAverage μ p ψ (F - H) := by
    simp only [haarAverage, map_sub, smul_sub, integral_sub (hint F) (hint H)]
  rw [hsub]
  have hmajor := (hψ.norm.integrable_of_hasCompactSupport (μ := μ) hψc.norm).mul_const ‖F - H‖
  calc
    ‖haarAverage μ p ψ (F - H)‖ ≤ ∫ y, ‖ψ y‖ * ‖F - H‖ ∂μ := by
      apply norm_integral_le_of_norm_le hmajor
      exact Eventually.of_forall fun y => by rw [norm_smul, LinearIsometry.norm_map]
    _ ≤ ‖(∫ y, ‖ψ y‖ ∂μ)‖ * ‖F - H‖ := by
      rw [integral_mul_const]
      gcongr
      exact le_abs_self _

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [BorelSpace G] in
private lemma exists_weightedIntegralCLM (ρ : Measure G) (w : G → ℂ)
    (hw : MemLp w p.conjExponent ρ) :
    ∃ L : Lp ℂ p ρ →L[ℝ] ℂ, ∀ F, L F = ∫ y, w y * F y ∂ρ := by
  let : Fact (1 ≤ p.conjExponent) := ⟨by unfold ENNReal.conjExponent; exact le_self_add⟩
  let B := (ContinuousLinearMap.mul ℝ ℂ).flip
  let L : Lp ℂ p ρ →L[ℝ] ℂ := (B.lpPairing ρ p p.conjExponent).flip (hw.toLp w)
  refine ⟨L, fun F => ?_⟩
  rw [show L F = B.lpPairing ρ p p.conjExponent F (hw.toLp w) from rfl,
    ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae (hw.coeFn_toLp.mono fun y hy => by simp [B, hy, mul_comm])

/-- Evaluation of the convolution at a fixed point is continuous on `Lᵖ`. -/
private lemma exists_convolution_eval (ψ : G → ℂ) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (x : G) :
    ∃ L : Lp ℂ p μ →L[ℝ] ℂ, ∀ (f : G → ℂ) (hf : MemLp f p μ),
      L (hf.toLp f) = ∫ y, ψ y * f (y⁻¹ * x) ∂μ := by
  let K := tsupport ψ
  let e := ((Homeomorph.inv G).trans (Homeomorph.mulRight x)).toMeasurableEquiv
  let ρ := μ.restrict K
  let ν := ρ.map e
  have he : ∀ y : G, e y = y⁻¹ * x := fun _ => rfl
  have hK : IsCompact K := hψc
  have hm : MeasurePreserving e ρ ν := ⟨e.measurable, rfl⟩
  have hmap : μ.map e = μ.inv := by
    have hcomp : (e : G → G) = Inv.inv ∘ (fun y => x⁻¹ * y) := by
      ext y
      simp [he, mul_inv_rev]
    rw [hcomp, ← Measure.map_map measurable_inv (measurable_const_mul x⁻¹),
      (measurePreserving_mul_left μ x⁻¹).map_eq, inv_def]
  have hν : ν = μ.inv.restrict (e '' K) := by
    rw [← hmap, Measure.restrict_map e.measurable (e.measurableEmbedding.measurableSet_image' hK.measurableSet),
      Set.preimage_image_eq _ e.injective]
  obtain ⟨c, hc⟩ := inv_restrict_le_smul_restrict μ (hK.image ((Homeomorph.inv G).trans
    (Homeomorph.mulRight x)).continuous)
  have hb : ν ≤ (c : ℝ≥0∞) • μ := by
    rw [hν]
    refine hc.trans ?_
    change (c : ℝ≥0∞) • μ.restrict (e '' K) ≤ (c : ℝ≥0∞) • μ
    exact smul_mono_right _ Measure.restrict_le_self
  let J : Lp ℂ p μ →L[ℝ] Lp ℂ p ν := Lp.LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hb
  let P : Lp ℂ p ν →L[ℝ] Lp ℂ p ρ :=
    (Lp.compMeasurePreservingₗᵢ ℝ e hm).toContinuousLinearMap
  obtain ⟨W, hW⟩ := exists_weightedIntegralCLM p ρ ψ
    ((hψ.memLp_of_hasCompactSupport hψc).restrict K)
  refine ⟨W.comp (P.comp J), fun f hf => ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hW]
  have hJ : ⇑(J (hf.toLp f)) =ᵐ[ν] f :=
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hb _).trans
      ((Measure.absolutelyContinuous_of_le_smul hb).ae_eq hf.coeFn_toLp)
  have hP : ⇑(P (J (hf.toLp f))) =ᵐ[ρ] f ∘ e :=
    (Lp.coeFn_compMeasurePreserving _ hm).trans (hm.quasiMeasurePreserving.ae_eq_comp hJ)
  calc
    (∫ y, ψ y * P (J (hf.toLp f)) y ∂ρ) = ∫ y in K, ψ y * f (y⁻¹ * x) ∂μ :=
      integral_congr_ae (hP.mono fun y hy => by simpa [he, Function.comp_def] using congrArg (ψ y * ·) hy)
    _ = ∫ y, ψ y * f (y⁻¹ * x) ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])


/-- Fubini identifies the two averages on continuous compactly supported functions. -/
private lemma haarAverage_ae_of_continuous (hp : p ≠ ⊤) {ψ f : G → ℂ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfp : MemLp f p μ) :
    (fun x => ∫ y, ψ y * f (y⁻¹ * x) ∂μ) =ᵐ[μ] ⇑(haarAverage μ p ψ (hfp.toLp f)) := by
  let k : G → G → ℂ := fun y x => ψ y * f (y⁻¹ * x)
  let C : G → ℂ := fun x => ∫ y, k y x ∂μ
  let S := tsupport ψ * tsupport f
  have hS : IsCompact S := IsCompact.mul hψc hfc
  have hk : Continuous (uncurry k) := by dsimp [k, uncurry]; fun_prop
  have hk_left (x y : G) (hy : y ∉ tsupport ψ) : k y x = 0 := by
    simp [k, image_eq_zero_of_notMem_tsupport hy]
  have hk_right (y x : G) (hx : x ∉ S) : k y x = 0 := by
    by_cases hy : y ∈ tsupport ψ
    · have hfz : y⁻¹ * x ∉ tsupport f := fun h => hx ⟨y, hy, y⁻¹ * x, h, by group⟩
      simp [k, image_eq_zero_of_notMem_tsupport hfz]
    · exact hk_left x y hy
  have hkC : HasCompactSupport (uncurry k) := by
    apply HasCompactSupport.intro' (hψc.prod hS) ((isClosed_tsupport ψ).prod hS.isClosed)
    rintro ⟨y, x⟩ h
    by_cases hy : y ∈ tsupport ψ
    · exact hk_right y x (fun hx => h ⟨hy, hx⟩)
    · exact hk_left x y hy
  have hC : Continuous C := by
    rw [← continuousOn_univ]
    apply continuousOn_integral_of_compact_support hψc (μ := μ)
    · exact (hk.comp continuous_swap).continuousOn
    · exact fun x y _ hy => hk_left x y hy
  have hCc : HasCompactSupport C := HasCompactSupport.intro' hS hS.isClosed fun x hx => by
    simp [C, hk_right _ _ hx]
  have hCp : MemLp C p μ := hC.memLp_of_hasCompactSupport hCc
  let I := haarAverage μ p ψ (hfp.toLp f)
  refine hCp.coeFn_toLp.symm.trans ?_
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hint (F : Lp ℂ p μ) (s : Set G) (hs : μ s < ⊤) : IntegrableOn F s μ :=
    integrableOn_Lp_of_measure_ne_top F Fact.out hs.ne
  apply Lp.ae_eq_of_forall_setIntegral_eq _ _ hp0 hp (fun s _ hs => hint _ s hs)
    (fun s _ hs => hint _ s hs)
  intro s _ hs
  let ρ := μ.restrict s
  let : IsFiniteMeasure ρ := ⟨by simpa [ρ] using hs⟩
  obtain ⟨W, hW⟩ := exists_weightedIntegralCLM p ρ (fun _ : G => (1 : ℂ)) (memLp_const 1)
  let L : Lp ℂ p μ →L[ℝ] ℂ := W.comp (LpToLpRestrictCLM G ℂ ℝ μ p s)
  have hL (F : Lp ℂ p μ) : L F = ∫ x in s, F x ∂μ := by
    simp only [L, ContinuousLinearMap.comp_apply, hW, one_mul]
    exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ s F)
  calc
    (∫ x in s, hCp.toLp C x ∂μ) = ∫ x, (∫ y, k y x ∂μ) ∂ρ :=
      integral_congr_ae (hCp.coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self))
    _ = ∫ y, (∫ x, k y x ∂ρ) ∂μ :=
      (integral_integral_swap_of_hasCompactSupport hk hkC).symm
    _ = ∫ y, L (ψ y • leftTranslate μ p y (hfp.toLp f)) ∂μ := by
      congr with y
      rw [hL]
      apply integral_congr_ae
      refine Filter.EventuallyEq.filter_mono (l := ae μ) ?_ (ae_mono (show ρ ≤ μ from Measure.restrict_le_self))
      filter_upwards [Lp.coeFn_smul (ψ y) (leftTranslate μ p y (hfp.toLp f)),
        leftTranslate_ae μ p y hfp] with x hx₁ hx₂
      simpa [k, Pi.smul_apply, hx₂, smul_eq_mul] using hx₁.symm
    _ = L I := L.integral_comp_comm (integrable_haarAverage μ p hp hψ hψc _)
    _ = ∫ x in s, I x ∂μ := hL I

omit [Fact (1 ≤ p)] in
/-- Adapted from `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` in Mathlib. Using
Urysohn cutoffs around compact sets suffices under the local compactness hypothesis. -/
private lemma exists_compact_approximation (hp : p ≠ ⊤) {f : G → ℂ} (hf : MemLp f p μ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : G → ℂ, eLpNorm (f - g) p μ ≤ ε ∧ Continuous g ∧ MemLp g p μ ∧ HasCompactSupport g := by
  apply hf.induction_dense hp _ _ _ _ hε
  rotate_left
  · rintro f g ⟨hfc, hfp, hfC⟩ ⟨hgc, hgp, hgC⟩
    exact ⟨hfc.add hgc, hfp.add hgp, hfC.add hgC⟩
  · rintro g ⟨_, hgp, _⟩
    exact hgp.aestronglyMeasurable
  intro z t ht htμ ε hε
  obtain ⟨δ, hδ0, hδ⟩ := exists_Lp_half ℂ μ p hε
  obtain ⟨η, hη0, hη⟩ := exists_eLpNorm_indicator_le (μ := μ) hp z hδ0.ne'
  have hη0' : (0 : ℝ≥0∞) < η := ENNReal.coe_pos.2 hη0
  obtain ⟨K, hKt, hK, hKclosed, hKtμ⟩ :=
    ht.exists_isCompact_isClosed_sdiff_lt htμ.ne hη0'.ne'
  obtain ⟨V, hKV, hV, _, hVKμ⟩ :=
    hK.measurableSet.exists_isOpen_sdiff_lt ((measure_mono hKt).trans_lt htμ).ne hη0'.ne'
  obtain ⟨a, haK, haC, haV, ha01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  let g : G → ℂ := fun x => a x • z
  have hgc : Continuous g := a.continuous.smul continuous_const
  have hgC : HasCompactSupport g := (show HasCompactSupport a from haC).smul_right
  have hgp : MemLp g p μ := hgc.memLp_of_hasCompactSupport hgC
  let KI := K.indicator (fun _ : G => z)
  let tI := t.indicator (fun _ : G => z)
  have h1 : eLpNorm (g - KI) p μ ≤ δ := by
    refine (eLpNorm_mono (g := (V \ K).indicator (fun _ : G => z)) fun x => ?_).trans (hη _ hVKμ.le)
    by_cases hxK : x ∈ K
    · simp [g, KI, hxK, haK hxK]
    by_cases hxV : x ∈ V
    · simp [g, KI, hxK, hxV, Real.norm_of_nonneg (ha01 x).1,
        mul_le_of_le_one_left (norm_nonneg z) (ha01 x).2]
    · have haz : a x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxV (haV h))
      simp [g, KI, hxK, hxV, haz]
  have h2 : eLpNorm (KI - tI) p μ ≤ δ := by
    rw [← eLpNorm_neg, neg_sub, show tI - KI = (t \ K).indicator (fun _ : G => z) from
      (indicator_sdiff hKt _).symm]
    exact hη _ hKtμ.le
  have hKI : AEStronglyMeasurable KI μ := aestronglyMeasurable_const.indicator hK.measurableSet
  have htI : AEStronglyMeasurable tI μ := aestronglyMeasurable_const.indicator ht
  refine ⟨g, ?_, hgc, hgp, hgC⟩
  simpa only [sub_add_sub_cancel] using
    (hδ _ _ (hgp.aestronglyMeasurable.sub hKI) (hKI.sub htI) h1 h2).le

/-- Extend the identification by density and an almost-everywhere convergent subsequence. -/
private lemma haarAverage_ae (hp : p ≠ ⊤) {ψ f : G → ℂ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hf : MemLp f p μ) :
    (fun x => ∫ y, ψ y * f (y⁻¹ * x) ∂μ) =ᵐ[μ] ⇑(haarAverage μ p ψ (hf.toLp f)) := by
  let A : Set (Lp ℂ p μ) := {F | ∃ (g : G → ℂ) (hg : MemLp g p μ),
    HasCompactSupport g ∧ Continuous g ∧ F = hg.toLp g}
  have hd : hf.toLp f ∈ closure A := by
    refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε => ?_
    obtain ⟨g, hgdist, hgc, hgp, hgC⟩ := exists_compact_approximation μ p hp hf hε.ne'
    refine ⟨hgp.toLp g, ⟨g, hgp, hgC, hgc, rfl⟩, ?_⟩
    rwa [Metric.mem_closedEBall', Lp.edist_toLp_toLp]
  obtain ⟨F, hFA, hF⟩ := mem_closure_iff_seq_limit.1 hd
  classical
  change ∀ i, ∃ (g : G → ℂ) (hg : MemLp g p μ),
    HasCompactSupport g ∧ Continuous g ∧ F i = hg.toLp g at hFA
  choose g hg hgC hgc hFg using hFA
  have hI := (continuous_haarAverage μ p hp hψ hψc).continuousAt.tendsto.comp hF
  obtain ⟨n, hn, hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hI).exists_seq_tendsto_ae
  have heq : ∀ᵐ x ∂μ, ∀ i, (∫ y, ψ y * g i (y⁻¹ * x) ∂μ) = haarAverage μ p ψ (F i) x := by
    rw [ae_all_iff]
    intro i
    rw [hFg i]
    exact haarAverage_ae_of_continuous μ p hp hψ hψc (hgc i) (hgC i) (hg i)
  filter_upwards [heq, hpoint] with x hx hxlim
  obtain ⟨L, hL⟩ := exists_convolution_eval μ p ψ hψ hψc x
  have hlim := L.continuous.continuousAt.tendsto.comp (hF.comp hn.tendsto_atTop)
  rw [hL f hf] at hlim
  have hseq (i : ℕ) : L (F (n i)) = haarAverage μ p ψ (F (n i)) x := by
    rw [hFg (n i), hL, hx (n i), ← hFg (n i)]
  exact tendsto_nhds_unique (hlim.congr hseq) hxlim

end


/- New corollaries and the independent target packaging by Shannon
(OpenAI Codex, GPT-6) for Alexander Richard Towell. -/
namespace HaarAveragePointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The scalar integral exists at *each* point, even when the original
representative is only a.e. strongly measurable. The local change of measure
is adapted from bhiaibogf's exists_convolution_eval above. -/
theorem scalar_integrable {ψ f : G → ℂ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hf : MemLp f p μ) (x : G) :
    Integrable (fun y => ψ y * f (y⁻¹ * x)) μ := by
  let K := tsupport ψ
  have hK : IsCompact K := hψc
  let e := ((Homeomorph.inv G).trans (Homeomorph.mulRight x)).toMeasurableEquiv
  let ν := (μ.restrict K).map e
  have he : ∀ y : G, e y = y⁻¹ * x := fun _ => rfl
  have hm : MeasurePreserving e (μ.restrict K) ν := ⟨e.measurable, rfl⟩
  have hmap : μ.map e = μ.inv := by
    have hcomp : (e : G → G) = Inv.inv ∘ (fun y => x⁻¹ * y) := by
      ext y
      simp [he, mul_inv_rev]
    rw [hcomp, ← Measure.map_map measurable_inv (measurable_const_mul x⁻¹),
      (measurePreserving_mul_left μ x⁻¹).map_eq, inv_def]
  have hν : ν = μ.inv.restrict (e '' K) := by
    rw [← hmap, Measure.restrict_map e.measurable
      (e.measurableEmbedding.measurableSet_image' hK.measurableSet),
      Set.preimage_image_eq _ e.injective]
  obtain ⟨c,hc⟩ := inv_restrict_le_smul_restrict μ (hK.image
    ((Homeomorph.inv G).trans (Homeomorph.mulRight x)).continuous)
  have hb : ν ≤ (c : ℝ≥0∞) • μ := by
    rw [hν]
    refine hc.trans ?_
    change (c : ℝ≥0∞) • μ.restrict (e '' K) ≤ (c : ℝ≥0∞) • μ
    exact smul_mono_right _ Measure.restrict_le_self
  have hy : MemLp (fun y => f (y⁻¹ * x)) p (μ.restrict K) :=
    (hf.of_measure_le_smul ENNReal.coe_ne_top hb).comp_measurePreserving hm
  have hq : MemLp ψ p.conjExponent (μ.restrict K) :=
    (hψ.memLp_of_hasCompactSupport hψc).restrict K
  have hs : IntegrableOn (fun y => ψ y * f (y⁻¹ * x)) K μ := by
    have z := hy.integrable_mul hq
    rw [mul_comm] at z
    exact z
  exact hs.integrable_of_forall_notMem_eq_zero
    (fun y hy => by simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport ψ from hy)])

/-- A single representative of the convolution is determined pointwise
by the input class, without choosing an a.e. set separately for each input. -/
theorem independent {ψ f g : G → ℂ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hf : MemLp f p μ) (hg : MemLp g p μ) (hfg : f =ᵐ[μ] g) (x : G) :
    (∫ y, ψ y * f (y⁻¹ * x) ∂μ) = ∫ y, ψ y * g (y⁻¹ * x) ∂μ := by
  obtain ⟨L,hL⟩ := exists_convolution_eval μ p ψ hψ hψc x
  rw [← hL f hf, ← hL g hg, MemLp.toLp_congr hf hg hfg]

end HaarAveragePointwise

theorem solution {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (ψ : G → ℂ) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (f : G → ℂ) (hf : MemLp f p μ) :
    (fun x : G => ∫ y, ψ y * f (y⁻¹ * x) ∂μ) =ᵐ[μ]
      ⇑(∫ y, ψ y • Lp.compMeasurePreserving (fun x : G => y⁻¹ * x)
        (measurePreserving_mul_left μ y⁻¹) (hf.toLp f) ∂μ) := by
  exact haarAverage_ae μ p hp hψ hψc hf
